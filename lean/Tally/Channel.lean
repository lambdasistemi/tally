/-!
# Tally — the channel machine

A tally channel is a pre-funded settlement account between a **payer** and a
**payee**: the payer funds it, hands the payee monotonically increasing
*spend certificates* off-chain, and the payee draws against the balance
on-chain, at will, against a cumulative counter kept in the channel.

The machine is a **restriction** of the subbit.xyz validator
(`kompact-io/subbit-xyz`, `aiken/lib/subbit/steps/*.ak`, read on 2026-09-12)
with one extension: the payer and payee are *credentials*, so a script policy
can stand in for the payee's key when the payee collects. Every constructor
and guard cites the ruling that licenses it in `docs/design/decisions.md`.

## Where the model is stricter than subbit's validator

* `notice` keeps the balance fixed; subbit's `close` allows the balance to
  increase in the same step.
* amounts are `Nat`; subbit's `sub` computes signed differences, so a draw of
  a negative amount (counter down, balance up) is accepted there and has no
  counterpart here.
* a `mutual` step is modelled as the only channel step of its transaction, as
  subbit's `Mutual` requires a solo channel input; the model refuses a mutual
  inside a multi-step batch rather than modelling Defer/Main.

## Vocabulary (shared with the docs)

| here | subbit | meaning |
|---|---|---|
| payer / payee | consumer / provider | who funds, who draws |
| `SpendCert`, `spent` | iou, owed | the payer's signed cumulative figure |
| `drawn` | subbed | cumulative amount the payee has taken |
| `balance` | value | what is locked at the script |
| `fund` / `draw` | add / sub | top-up / draw-down |
| `notice`, `underNotice`, `noticePeriod`, `noticeEnds` | close, Closed, close_period, elapse_at | the payer's notice |
| `settle` | settle | the payee's final draw under notice |
| `withdraw` / `reclaim` | end / elapse | the payer takes the remainder: after settlement / after a notice the payee ignored |

## Not modelled

* Signature verification: a certificate is evidence that already verified;
  the model checks only that it names this channel's certificate key and tag.
* Currency: one abstract unit per channel; cross-currency batches are out of
  scope (subbit `funds.md`: channels are mono-asset).
* The min-utxo floor on ada channels, transaction fees, and the Defer/Main
  batching mechanics beyond the solo-mutual rule.
* Where reclaimed value goes: `withdraw` and `reclaim` return the remainder to
  the payer by construction of the validator; the model records the channel
  leaving the ledger and nothing else.
* Policy provenance (D-007): `Env.policy` is a trusted input. That a policy was
  read from the datum of a reference input carrying the payee's NFT, and that
  only the payee can rewrite it, are properties of the payee's scripts, not of
  this machine.
* The unsecured tranche (D-015): a certified figure above the balance is not a
  modelled liability; the machine sees only `drawn ≤ spent` and `n ≤ balance`.
-/

namespace Tally

abbrev Key := Nat
abbrev Amount := Nat
abbrev Time := Nat
abbrev Tag := Nat
abbrev ScriptId := Nat

/-- Who may authorise a step. A `key` is satisfied by a signature in the
transaction; a `script` is satisfied when its policy holds over the whole
transaction (D-009: the one protocol change is widening the two participant
fields from a key hash to a credential). -/
inductive Credential where
  | key (k : Key)
  | script (s : ScriptId)
  deriving DecidableEq, Repr

/-- Fixed for the life of a channel (subbit `constants.md`). -/
structure Constants where
  /-- Binds certificates to this channel (subbit `tag.md`; D-003). -/
  tag : Tag
  /-- The key spend certificates must verify against (subbit `auth.md`). -/
  certKey : Key
  /-- Funds the channel; may give notice, withdraw and reclaim. -/
  payer : Credential
  /-- Draws against it; may draw and settle. -/
  payee : Credential
  /-- Minimum notice the payer must give before reclaiming (subbit `lifecycle.md`). -/
  noticePeriod : Time
  deriving DecidableEq, Repr

/-- The on-chain stage. `drawn` is the cumulative amount the payee has taken. -/
inductive Stage where
  | active (drawn : Amount)
  | underNotice (drawn : Amount) (noticeEnds : Time)
  | settled
  deriving DecidableEq, Repr

/-- One channel: its constants, its stage, and the balance locked at the script. -/
structure Channel where
  consts : Constants
  stage : Stage
  balance : Amount
  deriving DecidableEq, Repr

/-- A **spend certificate**: the payer's signature over `(tag, spent)`, where
`spent` is the cumulative amount the payer certifies as spent on this channel
(D-002: "it's a spent certificate, not an IOU"). Evidence only — `key` is the
key the signature verified against. -/
structure SpendCert where
  key : Key
  tag : Tag
  spent : Amount
  deriving DecidableEq, Repr

/-- The certificate names this channel: right key, right tag (D-003). -/
def SpendCert.binds (cert : SpendCert) (k : Constants) : Prop :=
  cert.key = k.certKey ∧ cert.tag = k.tag

instance (cert : SpendCert) (k : Constants) : Decidable (cert.binds k) :=
  inferInstanceAs (Decidable (cert.key = k.certKey ∧ cert.tag = k.tag))

/-- The steps of one channel (subbit `lifecycle.md`). -/
inductive Step where
  /-- Payer adds to the balance; the counter is untouched (issue #4's top-up). -/
  | fund (n : Amount)
  /-- Payee draws `n`, attested by a certificate; the channel stays active. -/
  | draw (n : Amount) (cert : SpendCert)
  /-- Payer gives notice; `noticeEnds` is when the payer may reclaim. -/
  | notice (noticeEnds : Time)
  /-- Payee's final draw during the notice period. -/
  | settle (n : Amount) (cert : SpendCert)
  /-- Payer takes the remainder after the payee settled. -/
  | withdraw
  /-- Payer takes everything after a notice period the payee ignored. -/
  | reclaim
  /-- Both consent: any continuation, no further check (subbit `mutual-txs.md`).
  A key consents by signing; a script consents through its policy's consent
  key (D-018). -/
  | mutual (next : Option Channel)
  deriving DecidableEq, Repr

/-- What a single step sees of its transaction: the satisfied credentials, the
scripts whose consent key signed, and the validity interval. -/
structure StepView where
  signers : List Credential
  /-- Scripts whose policy's `consentKey` is among the transaction's key
  signers: they may be party to a mutual (D-018). -/
  consents : List ScriptId
  lower : Time
  upper : Time

/-- A credential that **consents** to a rewrite: a key by its own signature, a
script by its policy's consent key having signed. A collection policy holding
is never consent: a transaction that releases nothing satisfies any policy
(audit F03; D-018). -/
def consents (v : StepView) : Credential → Prop
  | .key k => Credential.key k ∈ v.signers
  | .script s => s ∈ v.consents

instance (v : StepView) (c : Credential) : Decidable (consents v c) :=
  match c with
  | .key k => inferInstanceAs (Decidable (Credential.key k ∈ v.signers))
  | .script s => inferInstanceAs (Decidable (s ∈ v.consents))

/-- Why a step is refused. These are the simulator's refusal names; each maps
to one guard below. -/
inductive Refusal where
  | wrongStage
  | notAuthorised
  | zeroAmount
  | certMismatch
  | beyondCertified
  | insufficientBalance
  | noticeTooShort
  | noticeNotElapsed
  | duplicateChannel
  | mutualNotSolo
  deriving DecidableEq, Repr

/-- The authoritative machine. `ok none` takes the channel off the ledger;
`ok (some c')` is the continuing channel; `error` names the guard that
refused. -/
def stepFn (v : StepView) (c : Channel) : Step → Except Refusal (Option Channel)
  | .fund n =>
    match c.stage with
    | .active _ =>
      if n = 0 then .error .zeroAmount
      else if c.consts.payer ∈ v.signers then
        .ok (some { c with balance := c.balance + n })
      else .error .notAuthorised
    | _ => .error .wrongStage
  | .draw n cert =>
    match c.stage with
    | .active d =>
      if ¬ cert.binds c.consts then .error .certMismatch
      else if cert.spent < d + n then .error .beyondCertified
      else if c.balance < n then .error .insufficientBalance
      else if c.consts.payee ∈ v.signers then
        .ok (some { c with stage := .active (d + n), balance := c.balance - n })
      else .error .notAuthorised
    | _ => .error .wrongStage
  | .notice noticeEnds =>
    match c.stage with
    | .active d =>
      if noticeEnds < v.upper + c.consts.noticePeriod then .error .noticeTooShort
      else if c.consts.payer ∈ v.signers then
        .ok (some { c with stage := .underNotice d noticeEnds })
      else .error .notAuthorised
    | _ => .error .wrongStage
  | .settle n cert =>
    match c.stage with
    | .underNotice d _ =>
      if ¬ cert.binds c.consts then .error .certMismatch
      else if cert.spent < d + n then .error .beyondCertified
      else if c.balance < n then .error .insufficientBalance
      else if c.consts.payee ∈ v.signers then
        .ok (some { c with stage := .settled, balance := c.balance - n })
      else .error .notAuthorised
    | _ => .error .wrongStage
  | .withdraw =>
    match c.stage with
    | .settled =>
      if c.consts.payer ∈ v.signers then .ok none else .error .notAuthorised
    | _ => .error .wrongStage
  | .reclaim =>
    match c.stage with
    | .underNotice _ noticeEnds =>
      if v.lower < noticeEnds then .error .noticeNotElapsed
      else if c.consts.payer ∈ v.signers then .ok none
      else .error .notAuthorised
    | _ => .error .wrongStage
  | .mutual next =>
    if consents v c.consts.payer ∧ consents v c.consts.payee then .ok next
    else .error .notAuthorised

/-! ## Transactions and the delegated payee

A transaction steps many channels at once (subbit `batching.md`). This is
where the credential extension lives: a script credential is satisfied not by
a signature but by its **policy** holding over the whole transaction, checked
once (the withdraw-zero invocation). -/

/-- A payee's policy, read from the datum of a reference input that carries the
payee's NFT (D-007: "the delegator should come from an NFT datum so the payee
can change it"). -/
structure Policy where
  /-- The one channel the payee's proceeds may be funded into, named by its
  full constants (D-006: "the graph compresses only if there is only one
  hardcoded delegation"; D-005: "a hardcoded Bob spending channel"). A tag
  alone would let an impostor channel with the same tag collect. -/
  destination : Constants
  /-- How much of the proceeds may leave unaccounted — the keeper's fee
  carve-out (D-008). `0` pins every unit. -/
  carveOut : Amount
  /-- Smallest draw the policy accepts, against dust-sweep griefing. -/
  minSweep : Amount
  /-- The key whose signature is the script's consent to a mutual — the payee's
  cold key, the same key that may rewrite this policy (D-018). -/
  consentKey : Key
  deriving Repr

/-- One transaction: the channels it steps, the keys that signed it, and its
validity interval. -/
structure Tx where
  steps : List (Channel × Step)
  keySigners : List Key
  lower : Time
  upper : Time

/-- The policies in force, by script. A trusted input; see "Not modelled". -/
structure Env where
  policy : ScriptId → Policy

/-- What one step releases from a channel whose payee is script `s`. -/
def releasedBy (s : ScriptId) : Channel × Step → Amount
  | (c, .draw n _) => if c.consts.payee = .script s then n else 0
  | (c, .settle n _) => if c.consts.payee = .script s then n else 0
  | _ => 0

/-- What one step lands in script `s`'s own destination: a fund into the
channel the policy names, whose payer is `s` itself. A fund into a channel of
another payer counts for no script, so one fund never satisfies two policies. -/
def landedIn (s : ScriptId) (p : Policy) : Channel × Step → Amount
  | (c, .fund n) => if c.consts = p.destination ∧ c.consts.payer = .script s then n else 0
  | _ => 0

/-- Total drawn in `tx` from channels whose payee is script `s`. -/
def drawnFrom (s : ScriptId) (tx : Tx) : Amount :=
  (tx.steps.map (releasedBy s)).sum

/-- Total funded in `tx` into script `s`'s destination. -/
def fundedInto (s : ScriptId) (p : Policy) (tx : Tx) : Amount :=
  (tx.steps.map (landedIn s p)).sum

/-- Script `s` is satisfied by `tx`: what its channels release is covered by
what lands in its destination plus the carve-out, and a non-zero sweep meets
the minimum (D-004, D-006, D-008). -/
def policyHolds (env : Env) (tx : Tx) (s : ScriptId) : Bool :=
  let p := env.policy s
  let drawn := drawnFrom s tx
  decide (drawn ≤ fundedInto s p tx + p.carveOut) &&
    (decide (drawn = 0) || decide (p.minSweep ≤ drawn))

/-- Every script credential mentioned by a stepped channel. -/
def scriptsMentioned (tx : Tx) : List ScriptId :=
  tx.steps.foldr (fun (c, _) acc =>
    let one : Credential → List ScriptId
      | .script s => [s]
      | .key _ => []
    one c.consts.payer ++ one c.consts.payee ++ acc) []

/-- What every step of `tx` sees: the signing keys, every mentioned script whose
policy holds, and every mentioned script whose consent key signed. -/
def view (env : Env) (tx : Tx) : StepView :=
  { signers := tx.keySigners.map .key ++
      ((scriptsMentioned tx).filter (policyHolds env tx)).map .script
    consents := (scriptsMentioned tx).filter
      (fun s => decide ((env.policy s).consentKey ∈ tx.keySigners))
    lower := tx.lower
    upper := tx.upper }

/-- Whether a tag occurs in a list of tags. -/
def hasTag (t : Tag) : List Tag → Bool
  | [] => false
  | u :: us => t == u || hasTag t us

/-- No tag twice: a channel has one utxo at tip, so one step per transaction. -/
def nodupTags : List Tag → Bool
  | [] => true
  | t :: ts => !hasTag t ts && nodupTags ts

/-- Whether a step is a mutual. -/
def isMutual : Step → Bool
  | .mutual _ => true
  | _ => false

/-- Whether a batch contains a mutual step. -/
def hasMutual (l : List (Channel × Step)) : Bool :=
  l.any fun (_, st) => isMutual st

/-- Every step under one view, in order; the first refusal wins. -/
def stepAll (v : StepView) : List (Channel × Step) → Except Refusal (List (Option Channel))
  | [] => .ok []
  | (c, st) :: rest =>
    match stepFn v c st with
    | .error e => .error e
    | .ok r =>
      match stepAll v rest with
      | .error e => .error e
      | .ok rs => .ok (r :: rs)

/-- The tag of a stepped channel. -/
def tagOf (x : Channel × Step) : Tag := x.1.consts.tag

/-- The transaction machine: no tag twice, a mutual only as the solo channel
step of its transaction, then every step accepted under the shared view — or
the first refusal. -/
def txFn (env : Env) (tx : Tx) : Except Refusal (List (Option Channel)) :=
  if ¬ nodupTags (tx.steps.map tagOf) then .error .duplicateChannel
  else if 1 < tx.steps.length ∧ hasMutual tx.steps then .error .mutualNotSolo
  else stepAll (view env tx) tx.steps

end Tally
