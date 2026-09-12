import Tally.ChannelGoals

/-!
# Tally — accepting inversions

One `iff` per accepting branch of `stepFn` and for `txFn`: the exact source
shape, every guard, and the exact result of an accepted step, so that no
accepted behaviour exists that the interface does not name (audit finding F06).
Registered as I1–I8 in `docs/design/theorems.md`.
-/

namespace Tally

/-- I1. `fund` is accepted exactly when the channel is active, the amount is
non-zero and the payer signed; the result adds the amount to the balance. -/
theorem fund_ok_iff (v : StepView) (c : Channel) (n : Amount) (r : Option Channel) :
    stepFn v c (.fund n) = .ok r ↔
      (∃ d, c.stage = .active d) ∧ n ≠ 0 ∧ c.consts.payer ∈ v.signers ∧
        r = some { c with balance := c.balance + n } := by
  constructor
  · intro h
    simp only [stepFn] at h
    split_steps h
    exact ⟨⟨_, by assumption⟩, by assumption, by assumption, by simp_all⟩
  · rintro ⟨⟨d, hd⟩, hn, hp, rfl⟩
    simp [stepFn, hd, hn, hp]

/-- I2. `draw` is accepted exactly when the channel is active, the certificate
binds it, the counter plus the amount is within the certified figure, the
balance covers the amount and the payee signed; the result advances the
counter and lowers the balance by the amount. -/
theorem draw_ok_iff (v : StepView) (c : Channel) (n : Amount) (cert : SpendCert)
    (r : Option Channel) :
    stepFn v c (.draw n cert) = .ok r ↔
      ∃ d, c.stage = .active d ∧ cert.binds c.consts ∧ d + n ≤ cert.spent ∧
        n ≤ c.balance ∧ c.consts.payee ∈ v.signers ∧
        r = some { c with stage := .active (d + n), balance := c.balance - n } := by
  constructor
  · intro h
    simp only [stepFn] at h
    split_steps h
    exact ⟨_, by assumption, by simp_all, by omega', by omega', by assumption, by simp_all⟩
  · rintro ⟨d, hd, hc, hs, hb, hp, rfl⟩
    simp [stepFn, hd, hc, hp, Nat.not_lt.mpr hs, Nat.not_lt.mpr hb]

/-- I3. `notice` is accepted exactly when the channel is active, the notice
ends no sooner than the notice period past the upper bound, and the payer
signed; the result keeps the counter and records the notice end. -/
theorem notice_ok_iff (v : StepView) (c : Channel) (t : Time) (r : Option Channel) :
    stepFn v c (.notice t) = .ok r ↔
      ∃ d, c.stage = .active d ∧ v.upper + c.consts.noticePeriod ≤ t ∧
        c.consts.payer ∈ v.signers ∧ r = some { c with stage := .underNotice d t } := by
  constructor
  · intro h
    simp only [stepFn] at h
    split_steps h
    exact ⟨_, by assumption, by omega', by assumption, by simp_all⟩
  · rintro ⟨d, hd, ht, hp, rfl⟩
    simp [stepFn, hd, hp, Nat.not_lt.mpr ht]

/-- I4. `settle` is accepted exactly when the channel is under notice, the
certificate binds it, the counter plus the amount is within the certified
figure, the balance covers the amount and the payee signed; the result is the
settled channel with the balance lowered by the amount. -/
theorem settle_ok_iff (v : StepView) (c : Channel) (n : Amount) (cert : SpendCert)
    (r : Option Channel) :
    stepFn v c (.settle n cert) = .ok r ↔
      ∃ d t, c.stage = .underNotice d t ∧ cert.binds c.consts ∧ d + n ≤ cert.spent ∧
        n ≤ c.balance ∧ c.consts.payee ∈ v.signers ∧
        r = some { c with stage := .settled, balance := c.balance - n } := by
  constructor
  · intro h
    simp only [stepFn] at h
    split_steps h
    exact ⟨_, _, by assumption, by simp_all, by omega', by omega', by assumption, by simp_all⟩
  · rintro ⟨d, t, hd, hc, hs, hb, hp, rfl⟩
    simp [stepFn, hd, hc, hp, Nat.not_lt.mpr hs, Nat.not_lt.mpr hb]

/-- I5. `withdraw` is accepted exactly when the channel is settled and the
payer signed; the channel leaves the ledger. -/
theorem withdraw_ok_iff (v : StepView) (c : Channel) (r : Option Channel) :
    stepFn v c .withdraw = .ok r ↔
      c.stage = .settled ∧ c.consts.payer ∈ v.signers ∧ r = none := by
  constructor
  · intro h
    simp only [stepFn] at h
    split_steps h
    exact ⟨by assumption, by assumption, by simp_all⟩
  · rintro ⟨hd, hp, rfl⟩
    simp [stepFn, hd, hp]

/-- I6. `reclaim` is accepted exactly when the channel is under a notice that
ended at or before the lower bound and the payer signed; the channel leaves
the ledger. -/
theorem reclaim_ok_iff (v : StepView) (c : Channel) (r : Option Channel) :
    stepFn v c .reclaim = .ok r ↔
      ∃ d t, c.stage = .underNotice d t ∧ t ≤ v.lower ∧ c.consts.payer ∈ v.signers ∧
        r = none := by
  constructor
  · intro h
    simp only [stepFn] at h
    split_steps h
    exact ⟨_, _, by assumption, by omega', by assumption, by simp_all⟩
  · rintro ⟨d, t, hd, ht, hp, rfl⟩
    simp [stepFn, hd, hp, Nat.not_lt.mpr ht]

/-- I7. `mutual` is accepted exactly when both participants consent — a key by
signing, a script by its consent key; the result is whatever continuation the
transaction names. -/
theorem mutual_ok_iff (v : StepView) (c : Channel) (next r : Option Channel) :
    stepFn v c (.mutual next) = .ok r ↔
      consents v c.consts.payer ∧ consents v c.consts.payee ∧ r = next := by
  constructor
  · intro h
    simp only [stepFn] at h
    split_steps h
    rename_i hk
    exact ⟨hk.1, hk.2, by simp_all⟩
  · rintro ⟨h1, h2, rfl⟩
    simp [stepFn, h1, h2]

/-- I8. A transaction is accepted exactly when no tag repeats, a mutual is the
solo channel step if present, and every step is accepted in order under the
shared view. -/
theorem txFn_ok_iff (env : Env) (tx : Tx) (r : List (Option Channel)) :
    txFn env tx = .ok r ↔
      nodupTags (tx.steps.map tagOf) = true ∧
        ¬ (1 < tx.steps.length ∧ hasMutual tx.steps = true) ∧
        stepAll (view env tx) tx.steps = .ok r := by
  constructor
  · intro h
    unfold txFn at h
    split_steps h
    rename_i hnd hm
    exact ⟨by simpa using hnd, by simpa using hm, h⟩
  · rintro ⟨hnd, hm, hs⟩
    unfold txFn
    rw [if_neg (by simp [hnd]), if_neg (by simpa using hm)]
    exact hs

end Tally

#print axioms Tally.fund_ok_iff
#print axioms Tally.draw_ok_iff
#print axioms Tally.notice_ok_iff
#print axioms Tally.settle_ok_iff
#print axioms Tally.withdraw_ok_iff
#print axioms Tally.reclaim_ok_iff
#print axioms Tally.mutual_ok_iff
#print axioms Tally.txFn_ok_iff
