import Tally.Channel

/-!
# Tally — theorem surface

Numbered by `docs/design/theorems.md`; gaps in the numbering are the
register's, not a missing file. Every theorem cites the ruling it enforces in
`docs/design/decisions.md`.
-/

namespace Tally

/-- Split every `match` and `if` inside `h`, closing every branch where `h`
equates two distinct constructors. What remains are the accepting branches,
with each guard in context. -/
macro "split_steps" h:ident : tactic =>
  `(tactic| repeat' (split at $h:ident <;>
      try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at $h:ident))

/-- Turn `h : .ok (some x) = .ok (some c')` (or its simplified form) into `c' := x`. -/
macro "accept" h:ident : tactic =>
  `(tactic| ((try simp only [Except.ok.injEq, Option.some.injEq] at $h:ident); subst $h:ident))

/-- `omega` after exposing the `Nat` behind the domain aliases, which `omega`
does not unfold on its own. -/
macro "omega'" : tactic =>
  `(tactic| ((try simp only [Amount, Time, Tag, Key, ScriptId] at *) <;> omega))

/-- The counter of a staged channel, if it has one. -/
def drawnOf : Stage → Option Amount
  | .active d => some d
  | .underNotice d _ => some d
  | .settled => none

/-! ## Value and counter -/

/-- T1. **No premium.** A draw records exactly the value that left: the
counter advances by `n` and the balance drops by `n` (D-008: "can we pay the
fee back to alice via a subbed premium?" — no). -/
theorem draw_no_premium (v : StepView) (c c' : Channel) (n : Amount) (cert : SpendCert)
    (h : stepFn v c (.draw n cert) = .ok (some c')) :
    ∃ d, c.stage = .active d ∧ c'.stage = .active (d + n) ∧ c.balance = c'.balance + n := by
  simp only [stepFn] at h
  split_steps h
  accept h
  exact ⟨_, by assumption, rfl, by dsimp only; omega'⟩

/-- T2. **The certificate is the ceiling.** After a draw the counter does not
exceed the certified figure (D-002). -/
theorem draw_bounded_by_cert (v : StepView) (c c' : Channel) (n : Amount) (cert : SpendCert)
    (h : stepFn v c (.draw n cert) = .ok (some c')) :
    ∃ d, c'.stage = .active (d + n) ∧ d + n ≤ cert.spent := by
  simp only [stepFn] at h
  split_steps h
  accept h
  exact ⟨_, rfl, by omega'⟩

/-- T3. **The counter never decreases** across any continuing non-mutual
step. -/
theorem drawn_monotone (v : StepView) (c c' : Channel) (st : Step) (d d' : Amount)
    (h : stepFn v c st = .ok (some c'))
    (hm : ∀ next, st ≠ .mutual next)
    (hd : drawnOf c.stage = some d) (hd' : drawnOf c'.stage = some d') :
    d ≤ d' := by
  cases st with
  | «mutual» next => exact absurd rfl (hm next)
  | _ =>
    simp only [stepFn] at h
    split_steps h
    all_goals (accept h; simp_all [drawnOf]; try omega')

/-- T4. **A stale certificate moves nothing.** If the certified figure is
already drawn, an accepted draw is for zero (D-003). -/
theorem stale_cert_moves_nothing (v : StepView) (c c' : Channel) (n d : Amount)
    (cert : SpendCert)
    (h : stepFn v c (.draw n cert) = .ok (some c'))
    (hd : c.stage = .active d) (hs : cert.spent ≤ d) :
    n = 0 ∧ c'.balance = c.balance := by
  obtain ⟨d₀, hd₀, hst₀, hbal⟩ := draw_no_premium v c c' n cert h
  obtain ⟨d₁, hst₁, hle⟩ := draw_bounded_by_cert v c c' n cert h
  rw [hd, Stage.active.injEq] at hd₀
  rw [hst₀, Stage.active.injEq] at hst₁
  subst hd₀
  exact ⟨by omega', by omega'⟩

/-- T5. **A certificate binds one channel.** The wrong tag is refused before
anything else is looked at (D-003, subbit `tag.md`). -/
theorem cert_wrong_tag_refused (v : StepView) (c : Channel) (n d : Amount) (cert : SpendCert)
    (hd : c.stage = .active d) (ht : cert.tag ≠ c.consts.tag) :
    stepFn v c (.draw n cert) = .error .certMismatch := by
  simp [stepFn, hd, SpendCert.binds, ht]

/-- T22. **A certificate binds one key.** The wrong certificate key is refused
before anything else is looked at (D-003, subbit `auth.md`). -/
theorem cert_wrong_key_refused (v : StepView) (c : Channel) (n d : Amount) (cert : SpendCert)
    (hd : c.stage = .active d) (hk : cert.key ≠ c.consts.certKey) :
    stepFn v c (.draw n cert) = .error .certMismatch := by
  simp [stepFn, hd, SpendCert.binds, hk]

/-- T6. **Constants are preserved** by every continuing non-mutual step. -/
theorem constants_preserved (v : StepView) (c c' : Channel) (st : Step)
    (h : stepFn v c st = .ok (some c'))
    (hm : ∀ next, st ≠ .mutual next) :
    c'.consts = c.consts := by
  cases st with
  | «mutual» next => exact absurd rfl (hm next)
  | _ =>
    simp only [stepFn] at h
    split_steps h
    all_goals (accept h; rfl)

/-- T7. **Funding is only funding.** A fund leaves the stage untouched and
strictly increases the balance (issue #4). -/
theorem fund_only_funds (v : StepView) (c c' : Channel) (n : Amount)
    (h : stepFn v c (.fund n) = .ok (some c')) :
    c'.stage = c.stage ∧ c'.balance = c.balance + n ∧ 0 < n := by
  simp only [stepFn] at h
  split_steps h
  accept h
  exact ⟨rfl, rfl, Nat.pos_of_ne_zero (by assumption)⟩

/-- T8. **Settle is the last draw.** It is bounded by the certified remainder
and leaves the channel settled. -/
theorem settle_bounded (v : StepView) (c c' : Channel) (n : Amount) (cert : SpendCert)
    (h : stepFn v c (.settle n cert) = .ok (some c')) :
    ∃ d t, c.stage = .underNotice d t ∧ d + n ≤ cert.spent ∧
      c'.balance + n = c.balance ∧ c'.stage = .settled := by
  simp only [stepFn] at h
  split_steps h
  accept h
  exact ⟨_, _, by assumption, by omega', by dsimp only; omega', rfl⟩

/-! ## Authorisation -/

/-- T9. **Only the payee draws.** Draw and settle require the payee credential
satisfied. -/
theorem draw_requires_payee (v : StepView) (c : Channel) (n : Amount) (cert : SpendCert)
    (r : Option Channel)
    (h : stepFn v c (.draw n cert) = .ok r ∨ stepFn v c (.settle n cert) = .ok r) :
    c.consts.payee ∈ v.signers := by
  rcases h with h | h
  all_goals (simp only [stepFn] at h; split_steps h; assumption)

/-- T10. **Only the payer funds, gives notice, withdraws and reclaims.** -/
theorem payer_steps_require_payer (v : StepView) (c : Channel) (st : Step) (r : Option Channel)
    (hst : (∃ n, st = .fund n) ∨ (∃ t, st = .notice t) ∨ st = .withdraw ∨ st = .reclaim)
    (h : stepFn v c st = .ok r) :
    c.consts.payer ∈ v.signers := by
  rcases hst with ⟨n, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  all_goals (simp only [stepFn] at h; split_steps h; assumption)

/-- A key-signed credential is a key among the signers. -/
theorem keySigned_iff (v : StepView) (cr : Credential) :
    keySigned v cr ↔ ∃ k, cr = .key k ∧ Credential.key k ∈ v.signers := by
  cases cr with
  | key k => simp [keySigned]
  | script s => simp [keySigned]

/-- T11. **Mutual needs both.** -/
theorem mutual_requires_both (v : StepView) (c : Channel) (next r : Option Channel)
    (h : stepFn v c (.mutual next) = .ok r) :
    c.consts.payer ∈ v.signers ∧ c.consts.payee ∈ v.signers := by
  simp only [stepFn] at h
  split_steps h
  rename_i hk
  obtain ⟨k, hk1, hm1⟩ := (keySigned_iff v _).mp hk.1
  obtain ⟨k', hk2, hm2⟩ := (keySigned_iff v _).mp hk.2
  exact ⟨hk1 ▸ hm1, hk2 ▸ hm2⟩

/-- T24. **Mutual is by keys only.** An accepted mutual has a key on both
sides: a script credential never consents to a rewrite (D-016). -/
theorem mutual_key_only (v : StepView) (c : Channel) (next r : Option Channel)
    (h : stepFn v c (.mutual next) = .ok r) :
    (∃ k, c.consts.payer = .key k) ∧ (∃ k', c.consts.payee = .key k') := by
  simp only [stepFn] at h
  split_steps h
  rename_i hk
  obtain ⟨k, hk1, -⟩ := (keySigned_iff v _).mp hk.1
  obtain ⟨k', hk2, -⟩ := (keySigned_iff v _).mp hk.2
  exact ⟨⟨k, hk1⟩, ⟨k', hk2⟩⟩

/-! ## Notice period -/

/-- T12. **Notice cannot be shortened.** The notice ends at least the notice
period past the transaction's upper bound. -/
theorem notice_respects_period (v : StepView) (c c' : Channel) (t : Time)
    (h : stepFn v c (.notice t) = .ok (some c')) :
    v.upper + c.consts.noticePeriod ≤ t ∧
      ∃ d, c.stage = .active d ∧ c'.stage = .underNotice d t := by
  simp only [stepFn] at h
  split_steps h
  accept h
  exact ⟨by omega', _, by assumption, rfl⟩

/-- T13. **Reclaim waits.** The payer reclaims only from a channel under
notice, and only once the notice has ended before the transaction's lower
bound. -/
theorem reclaim_not_early (v : StepView) (c : Channel)
    (h : stepFn v c .reclaim = .ok none) :
    ∃ d t, c.stage = .underNotice d t ∧ t ≤ v.lower := by
  simp only [stepFn] at h
  split_steps h
  exact ⟨_, _, by assumption, by omega'⟩

/-- T18. **Withdraw only after settlement.** The payer takes the remainder
only once the payee has settled. -/
theorem withdraw_only_after_settle (v : StepView) (c : Channel)
    (h : stepFn v c .withdraw = .ok none) :
    c.stage = .settled := by
  simp only [stepFn] at h
  split_steps h
  assumption

/-! ## The delegated payee -/

/-- A script whose policy holds is among the signers every step sees. -/
theorem script_in_view (env : Env) (tx : Tx) (s : ScriptId)
    (hmem : s ∈ scriptsMentioned tx) (hpol : policyHolds env tx s = true) :
    Credential.script s ∈ (view env tx).signers := by
  simp only [view, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr ⟨s, ⟨hmem, hpol⟩, rfl⟩

/-- The sweep — draw `n` from `a`, fund `n` into `b` — is accepted whenever
both channels' credentials are among the signers every step sees. -/
theorem sweep_accepted (env : Env) (tx : Tx) (a b : Channel) (n da db : Amount)
    (cert : SpendCert)
    (hsteps : tx.steps = [(a, .draw n cert), (b, .fund n)])
    (ha : a.stage = .active da) (hcert : cert.binds a.consts)
    (hspent : da + n ≤ cert.spent) (hbal : n ≤ a.balance)
    (hb : b.stage = .active db) (hpos : 0 < n)
    (htag : a.consts.tag ≠ b.consts.tag)
    (hsa : a.consts.payee ∈ (view env tx).signers)
    (hsb : b.consts.payer ∈ (view env tx).signers) :
    txFn env tx
      = .ok [some { a with stage := .active (da + n), balance := a.balance - n },
             some { b with balance := b.balance + n }] := by
  have hne : (a.consts.tag == b.consts.tag) = false := beq_eq_false_iff_ne.mpr htag
  have h1 : stepFn (view env tx) a (.draw n cert)
      = .ok (some { a with stage := .active (da + n), balance := a.balance - n }) := by
    simp [stepFn, ha, hcert, hsa, Nat.not_lt.mpr hspent, Nat.not_lt.mpr hbal]
  have h2 : stepFn (view env tx) b (.fund n)
      = .ok (some { b with balance := b.balance + n }) := by
    simp [stepFn, hb, hsb, Nat.pos_iff_ne_zero.mp hpos]
  unfold txFn
  rw [hsteps]
  rw [if_neg (by simp [nodupTags, tagOf, hasTag, hne]), if_neg (by simp [hasMutual, isMutual])]
  simp [stepAll, h1, h2]

/-- T14. **The payee does not transact.** With a script payee and a script
payer at the destination, the sweep — draw from `a`, fund `b` — is accepted
with no key signature at all (D-004: "the point was that Bob doesn't need to
transact"; D-005: the payer may perform it). -/
theorem sweep_needs_no_key (env : Env) (tx : Tx) (s : ScriptId) (a b : Channel)
    (n da db : Amount) (cert : SpendCert)
    (hsteps : tx.steps = [(a, .draw n cert), (b, .fund n)])
    (hkeys : tx.keySigners = [])
    (ha : a.stage = .active da) (hpa : a.consts.payee = .script s)
    (hcert : cert.binds a.consts) (hspent : da + n ≤ cert.spent) (hbal : n ≤ a.balance)
    (hb : b.stage = .active db) (hpb : b.consts.payer = .script s)
    (hdest : b.consts = (env.policy s).destination)
    (hmin : (env.policy s).minSweep ≤ n) (hpos : 0 < n)
    (htag : a.consts.tag ≠ b.consts.tag) :
    txFn env tx
      = .ok [some { a with stage := .active (da + n), balance := a.balance - n },
             some { b with balance := b.balance + n }] := by
  have hpol : policyHolds env tx s = true := by
    have hdp : (env.policy s).destination.payer = .script s := hdest ▸ hpb
    simp [policyHolds, drawnFrom, fundedInto, hsteps, releasedBy, landedIn, hpa, hdest, hdp, hmin]
  have hmem : s ∈ scriptsMentioned tx := by
    simp [scriptsMentioned, hsteps, hpa, hpb]
  have hsig := script_in_view env tx s hmem hpol
  have _ := hkeys
  exact sweep_accepted env tx a b n da db cert hsteps ha hcert hspent hbal hb hpos htag
    (by rw [hpa]; exact hsig) (by rw [hpb]; exact hsig)

/-- T21. **The key-signed sweep works today.** With key credentials on both
sides and the key among the signers, the same sweep is accepted — the
baseline that needs no protocol change (story 0). -/
theorem sweep_with_key (env : Env) (tx : Tx) (k : Key) (a b : Channel)
    (n da db : Amount) (cert : SpendCert)
    (hsteps : tx.steps = [(a, .draw n cert), (b, .fund n)])
    (hkeys : k ∈ tx.keySigners)
    (ha : a.stage = .active da) (hpa : a.consts.payee = .key k)
    (hcert : cert.binds a.consts) (hspent : da + n ≤ cert.spent) (hbal : n ≤ a.balance)
    (hb : b.stage = .active db) (hpb : b.consts.payer = .key k) (hpos : 0 < n)
    (htag : a.consts.tag ≠ b.consts.tag) :
    txFn env tx
      = .ok [some { a with stage := .active (da + n), balance := a.balance - n },
             some { b with balance := b.balance + n }] := by
  have hsig : Credential.key k ∈ (view env tx).signers := by
    simp only [view, List.mem_append, List.mem_map]
    exact Or.inl ⟨k, hkeys, rfl⟩
  exact sweep_accepted env tx a b n da db cert hsteps ha hcert hspent hbal hb hpos htag
    (by rw [hpa]; exact hsig) (by rw [hpb]; exact hsig)

/-- Every step of an accepted batch was itself accepted. -/
theorem stepAll_ok_of_mem (v : StepView) (l : List (Channel × Step)) (r : List (Option Channel))
    (h : stepAll v l = .ok r) (x : Channel × Step) (hx : x ∈ l) :
    ∃ y, stepFn v x.1 x.2 = .ok y := by
  induction l generalizing r with
  | nil => exact absurd hx List.not_mem_nil
  | cons hd tl ih =>
    obtain ⟨c, st⟩ := hd
    simp only [stepAll] at h
    split_steps h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, by assumption⟩
    · exact ih _ (by assumption) hx'

/-- A positive total of releases has a positive contributor. -/
theorem exists_release_pos (s : ScriptId) (l : List (Channel × Step))
    (h : 0 < (l.map (releasedBy s)).sum) :
    ∃ x ∈ l, 0 < releasedBy s x := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hhd : 0 < releasedBy s hd
    · exact ⟨hd, List.mem_cons_self, hhd⟩
    · have : 0 < (tl.map (releasedBy s)).sum := by omega'
      obtain ⟨x, hx, hpos⟩ := ih this
      exact ⟨x, List.mem_cons_of_mem hd hx, hpos⟩

/-- A step that releases for script `s` was authorised by `s`'s policy. -/
theorem policy_of_release (env : Env) (tx : Tx) (s : ScriptId) (x : Channel × Step)
    (hpos : 0 < releasedBy s x)
    (hok : ∃ y, stepFn (view env tx) x.1 x.2 = .ok y) :
    policyHolds env tx s = true := by
  obtain ⟨c, st⟩ := x
  obtain ⟨y, hy⟩ := hok
  have hmem : Credential.script s ∈ (view env tx).signers := by
    cases st with
    | draw n cert =>
      simp only [releasedBy] at hpos
      split at hpos
      · rename_i hp; exact hp ▸ draw_requires_payee _ c n cert y (Or.inl hy)
      · omega'
    | settle n cert =>
      simp only [releasedBy] at hpos
      split at hpos
      · rename_i hp; exact hp ▸ draw_requires_payee _ c n cert y (Or.inr hy)
      · omega'
    | _ => simp [releasedBy] at hpos
  simp only [view, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨k, -, hk⟩ | ⟨s', ⟨-, hpol⟩, hs⟩
  · exact absurd hk (by simp)
  · cases hs; exact hpol

/-- An accepted transaction's batch was accepted under the shared view. -/
theorem stepAll_of_txFn (env : Env) (tx : Tx) (r : List (Option Channel))
    (h : txFn env tx = .ok r) : stepAll (view env tx) tx.steps = .ok r := by
  unfold txFn at h
  split_steps h
  exact h

/-- T15. **Pinned destination.** In an accepted transaction, what a script
payee's channels release is covered by what lands in its destination plus the
carve-out; with `carveOut = 0` every unit is pinned (D-006, D-008). -/
theorem pinned_destination (env : Env) (tx : Tx) (s : ScriptId) (r : List (Option Channel))
    (h : txFn env tx = .ok r) (hdraw : 0 < drawnFrom s tx) :
    drawnFrom s tx ≤ fundedInto s (env.policy s) tx + (env.policy s).carveOut := by
  have h := stepAll_of_txFn env tx r h
  obtain ⟨x, hx, hpos⟩ := exists_release_pos s tx.steps hdraw
  have hpol := policy_of_release env tx s x hpos (stepAll_ok_of_mem _ _ _ h x hx)
  simp only [policyHolds, Bool.and_eq_true, decide_eq_true_eq] at hpol
  exact hpol.1

/-- What one accepted step actually took out of a channel whose payee is
script `s`: the balance drop of its continuing output. A terminal step returns
the remainder to the payer and takes nothing for the payee. -/
def released (s : ScriptId) : Channel × Step → Option Channel → Amount
  | (c, _), some c' => if c.consts.payee = .script s then c.balance - c'.balance else 0
  | _, none => 0

/-- The balance drops of a batch, step by step against its results. -/
def releasedAll (s : ScriptId) : List (Channel × Step) → List (Option Channel) → Amount
  | x :: xs, r :: rs => released s x r + releasedAll s xs rs
  | _, _ => 0

/-- For an accepted step, the balance that left a script payee's channel is
exactly what the policy counts as released. -/
theorem released_eq_releasedBy (v : StepView) (s : ScriptId) (c : Channel) (st : Step)
    (r : Option Channel) (h : stepFn v c st = .ok r) :
    released s (c, st) r = releasedBy s (c, st) := by
  cases st with
  | fund n =>
    simp only [stepFn] at h; split_steps h; accept h
    simp [released, releasedBy]
  | draw n cert =>
    simp only [stepFn] at h; split_steps h; accept h
    simp only [released, releasedBy]
    (try split)
    all_goals omega'
  | notice t =>
    simp only [stepFn] at h; split_steps h; accept h
    simp [released, releasedBy]
  | settle n cert =>
    simp only [stepFn] at h; split_steps h; accept h
    simp only [released, releasedBy]
    (try split)
    all_goals omega'
  | withdraw =>
    simp only [stepFn] at h; split_steps h; subst h
    simp [released, releasedBy]
  | reclaim =>
    simp only [stepFn] at h; split_steps h; subst h
    simp [released, releasedBy]
  | «mutual» next =>
    have hk := mutual_key_only v c next r h
    obtain ⟨-, k', hk'⟩ := hk
    cases r with
    | none => simp [released, releasedBy]
    | some c' => simp [released, releasedBy, hk']

/-- Over an accepted batch, the balance drops sum to the policy's releases. -/
theorem releasedAll_eq_drawn (v : StepView) (s : ScriptId) (l : List (Channel × Step))
    (r : List (Option Channel)) (h : stepAll v l = .ok r) :
    releasedAll s l r = (l.map (releasedBy s)).sum := by
  induction l generalizing r with
  | nil => simp only [stepAll] at h; cases h; simp [releasedAll]
  | cons hd tl ih =>
    obtain ⟨c, st⟩ := hd
    simp only [stepAll] at h
    split_steps h
    subst h
    simp only [releasedAll, List.map_cons, List.sum_cons]
    rw [released_eq_releasedBy v s c st _ (by assumption), ih _ (by assumption)]

/-- T23. **What leaves is what is counted.** In an accepted transaction the
balance that actually left a script payee's channels is covered by what landed
in its destination plus the carve-out — the effect-level form of T15, which a
release accounting that ignored a step kind could not satisfy (F08/M27). -/
theorem script_release_bounded (env : Env) (tx : Tx) (s : ScriptId) (r : List (Option Channel))
    (h : txFn env tx = .ok r) (hpos : 0 < releasedAll s tx.steps r) :
    releasedAll s tx.steps r ≤ fundedInto s (env.policy s) tx + (env.policy s).carveOut := by
  have hs := stepAll_of_txFn env tx r h
  have heq := releasedAll_eq_drawn (view env tx) s tx.steps r hs
  have hdraw : 0 < drawnFrom s tx := by unfold drawnFrom; omega'
  have := pinned_destination env tx s r h hdraw
  unfold drawnFrom at this
  omega'

/-- T20. **Minimum sweep.** A non-zero draw through a script payee meets the
policy's minimum, so dust sweeps cannot churn the payee's channels. -/
theorem min_sweep_enforced (env : Env) (tx : Tx) (s : ScriptId) (r : List (Option Channel))
    (h : txFn env tx = .ok r) (hdraw : 0 < drawnFrom s tx) :
    (env.policy s).minSweep ≤ drawnFrom s tx := by
  have h := stepAll_of_txFn env tx r h
  obtain ⟨x, hx, hpos⟩ := exists_release_pos s tx.steps hdraw
  have hpol := policy_of_release env tx s x hpos (stepAll_ok_of_mem _ _ _ h x hx)
  simp only [policyHolds, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpol
  rcases hpol.2 with h0 | hm
  · omega'
  · exact hm

/-- `hasTag` decides membership. -/
theorem hasTag_iff (t : Tag) (ts : List Tag) : hasTag t ts = true ↔ t ∈ ts := by
  induction ts with
  | nil => simp [hasTag]
  | cons u us ih => simp [hasTag, ih]

/-- A tag-nodup list: the head's tag is not among the tail's, and the tail is
tag-nodup. -/
theorem nodupTags_cons (t : Tag) (ts : List Tag) :
    nodupTags (t :: ts) = true ↔ t ∉ ts ∧ nodupTags ts = true := by
  simp [nodupTags, ← hasTag_iff]

/-- Distinct members of a tag-nodup list carry distinct tags. -/
theorem nodupTags_ne (l : List (Channel × Step)) (hnd : nodupTags (l.map tagOf) = true)
    (x y : Channel × Step) (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    tagOf x ≠ tagOf y := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons hd tl ih =>
    rw [List.map_cons, nodupTags_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · intro heq; exact hnotin (heq ▸ List.mem_map_of_mem hy')
    · intro heq; exact hnotin (heq.symm ▸ List.mem_map_of_mem hx')
    · exact ih hnd' hx' hy'

/-- T16. **One hop per transaction.** A channel funded in a transaction is not
drawn in the same transaction: the conveyor advances one channel per
transaction, never serially. -/
theorem no_serial_hop (env : Env) (tx : Tx) (r : List (Option Channel))
    (c c' : Channel) (n n' : Amount) (cert : SpendCert)
    (h : txFn env tx = .ok r)
    (h1 : (c, .fund n) ∈ tx.steps) (h2 : (c', .draw n' cert) ∈ tx.steps) :
    c.consts.tag ≠ c'.consts.tag := by
  unfold txFn at h
  split_steps h
  rename_i hnd _
  exact nodupTags_ne tx.steps (by simpa using hnd) _ _ h1 h2 (by simp)

/-- T17. **A key payee still needs its key.** The delegation is opt-in: with a
key payee, no policy can stand in for the signature. -/
theorem key_payee_needs_key (env : Env) (tx : Tx) (r : List (Option Channel))
    (c : Channel) (n : Amount) (cert : SpendCert) (k : Key)
    (h : txFn env tx = .ok r)
    (hc : (c, .draw n cert) ∈ tx.steps) (hk : c.consts.payee = .key k) :
    k ∈ tx.keySigners := by
  have h := stepAll_of_txFn env tx r h
  obtain ⟨y, hy⟩ := stepAll_ok_of_mem _ _ _ h _ hc
  have hmem := draw_requires_payee _ c n cert y (Or.inl hy)
  rw [hk] at hmem
  simp only [view, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨k', hk', heq⟩ | ⟨s', -, hs⟩
  · cases heq; exact hk'
  · exact absurd hs (by simp)

end Tally

#print axioms Tally.draw_no_premium
#print axioms Tally.draw_bounded_by_cert
#print axioms Tally.drawn_monotone
#print axioms Tally.stale_cert_moves_nothing
#print axioms Tally.cert_wrong_tag_refused
#print axioms Tally.constants_preserved
#print axioms Tally.fund_only_funds
#print axioms Tally.settle_bounded
#print axioms Tally.draw_requires_payee
#print axioms Tally.payer_steps_require_payer
#print axioms Tally.mutual_requires_both
#print axioms Tally.notice_respects_period
#print axioms Tally.reclaim_not_early
#print axioms Tally.sweep_needs_no_key
#print axioms Tally.pinned_destination
#print axioms Tally.no_serial_hop
#print axioms Tally.key_payee_needs_key
#print axioms Tally.withdraw_only_after_settle
#print axioms Tally.min_sweep_enforced
#print axioms Tally.sweep_with_key
#print axioms Tally.cert_wrong_key_refused
#print axioms Tally.script_release_bounded
#print axioms Tally.mutual_key_only
