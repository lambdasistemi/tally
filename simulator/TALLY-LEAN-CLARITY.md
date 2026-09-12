# Tally — the clarity record

**Single-seat caveat (required by `system-design`).** The same Claude family
wrote `lean/Tally/Channel.lean`, `lean/Tally/ChannelGoals.lean` and this
simulator, in the same session. The "from the Lean alone" measurement below is
therefore weakened: the simulator seat never saw the design conversation, the
decisions file or any docs beyond the theorem register — that is all it can
honestly say. Inputs were exactly `Channel.lean`, `ChannelGoals.lean`, `ChannelInversions.lean`
(after the repair slice), `lean/CHANNEL-MUTANTS.md`, `docs/design/theorems.md`,
`simulator/TALLY-STORIES.md`, `lean/lakefile.lean` and `lean-toolchain`. The
audit report itself was not an input: the F01/F02/F04 witnesses below are
reconstructed from the coordinator's one-line descriptions and the mutant
ledger (M29, M30, M33), not read from the audit.

Every point below is one the Lean did not decide, or one where a doc comment,
a story and a definition disagree. Each names its source and what was decided;
none is presented as a fact of the model.

## The measurement

The scenario gate was written against a stub core (every step refused
`wrongStage`, no theorem property) and seen red on every accepted expectation
(`scratchpad/gate-red-1.txt`). After the transcription of `stepFn` / `txFn`,
the only disagreement with the pinned stories was C-04 below — a story-level
ambiguity, not a transcription gap. On the first comparison with the Lean
driver's corpus, all 43 transaction steps of the ten stories found their cell
and agreed, refusal names included; the grid and traces (2288 step cells, 315
transaction cells) replayed identically. The transcription needed nothing
outside the two Lean files.

## The repair slice (second pass)

The Lean changed after an independent audit (`Policy.destination` by full
constants; `landedIn` requires the destination's payer to be the script;
`keySigned` and a key-only `mutual`; `mutualNotSolo`; T22–T24; I1–I8). Both
gates were run against the new Lean with the simulator unchanged and seen red
for exactly the changed surfaces (`scratchpad/delta-gate-red-1.txt`,
`delta-trace-red-1.txt`): the parser listed the two `keySigned` sites, the
`¬ nodupTags` site, the two `mutualNotSolo` conjuncts, the new constructor,
the five new defs, the three new theorem names and every changed story clause;
the driver no longer compiled. After the transcription every cell agreed on
the first comparison again (2647 cells; the 47 story steps all found their
cell). C-04 is settled by the stories file now: the fork plays it as written.

## Decisions the Lean left open

## The consent slice (third pass)

The Lean changed again (b279586): `Policy` gained `consentKey` (D-018), `StepView`
gained `consents`, and `consents` replaced `keySigned` — a key consents by its
signature, a script when its policy's consent key signed; the `.mutual` arm now
requires `consents v payer ∧ consents v payee`. The goals file dropped
`keySigned_iff` and `mutual_key_only`, added `consents_key`, `consents_script`,
`not_mutual_of_isMutual_false` and `mutual_needs_consent`, and restated
`mutual_requires_both`, `released_eq_releasedBy`, `releasedAll_eq_drawn`,
`script_release_bounded` and `mutual_ok_iff`. Both gates were run against the new
Lean with the simulator unchanged and seen red for exactly the changed surfaces:
the guard table listed the two old `keySigned` sites, the transcribed-defs list
diverged, every story-9 clause and pin quoted the removed names, and the driver
did not compile. After this pass's transcription the corpus regenerated at sha256
69cb4f1b… (2288 step cells, 371 transaction cells), all 47 story transaction
steps found their cell and agreed on the first comparison, and the self-tests red
every mutant (61 scenario, 19 trace) — including two new ones for the new guard,
'a script consents whenever its policy holds' and 'consentKey ignored', each
redding story 9's against-script fork. Story 9 was rewritten around story 6's
script channel: its consent-key value is the cast's own key (C-29), and its
against-script fork pins the whole view (C-25).

## Decisions the Lean left open

| id | what the Lean does not decide | decided | source |
|---|---|---|---|
| C-01 | There is no opening step: `Channel` exists, `stepFn` only continues or ends one. | Every story seeds its channels (`seed` in the scenario; the tree's root is "the channels as the story opens"); free play seeds story 1's channels. An "open" is not a Lean step and exhibits nothing. | simulator |
| C-02 | The cast, the keys, the script ids, the tags. | Alice 1, Bob 2 (script 20), Carol 3 (script 30), Kay 4, Mallory 5; the unnamed "second payer" of story 5 is key 7; tags 1–7 per story. `certKey` is the payer's key for key payers (1, 7) and the human behind a script payer (2 for Bob's script, 3 for Carol's). Consent keys follow the same cast: Bob's script's `consentKey` is 2 (Bob's cold key), Carol's script's is 3 (C-29). | stories; the choices are the simulator's |
| C-03 | Story 10's "every position a script": Alice's payer position and the payee of Carol's payable. | Alice stays a key payer (she funds); Carol's payable closes the loop to Alice (tag 3, payee key 1) since the stories name no fourth party. Read "every swept position is a script". | stories, simulator |
| C-04 | Story 1 originally said "presenting the 50 certificate after drawing 70 draws nothing"; `stepFn` refuses `cert.spent < d + n` = `50 < 70 + 0` → `beyondCertified`, even for a draw of 0. | **Settled by the stories file** (second pass): it now says the 50 certificate is refused `beyondCertified` and the 70 re-presented draws nothing. The fork plays exactly that; F-2 below is closed. | story, settled |
| C-05 | Story 2 names `reclaim_not_early` on a refused reclaim; the theorem quantifies over accepted reclaims (`= .ok none`). | Atom `2.reclaim-theorem` is an **omission** (over-attribution); story 3's accepted reclaim exhibits it. | stories vs goals |
| C-06 | Certificates are arguments of a draw; the Lean has no off-chain layer and no inventory. | The session keeps `certs` as inventory (what Bob holds); the machine reads only the certificate a draw presents. A certificate step is a ≡ node, not a transaction. | simulator |
| C-07 | Story 5's Money bullet is a three-step batch (draw 40, draw 25, fund 65); `sweep_with_key` is stated for exactly two steps of one amount. | The trunk plays the batch (it exhibits the batch lemmas, `no_serial_hop`, `key_payee_needs_key`); a fork "the two-channel sweep the theorem states" exhibits `sweep_with_key` and `sweep_accepted`. The story's tie is on the fork. | goals vs stories |
| C-08 | "exhausting it never ends it" (story 4) is not a theorem of the goals file. | Omission with a note: the only `.ok none` results are withdraw, reclaim and mutual. A candidate theorem for the register. | stories |
| C-09 | The bare donation (story 6): anyone funds a script-payer channel with no key, because `drawnFrom = 0` makes `policyHolds` true. | Played as the Lean allows it today (fork `donation`, accepted); recorded as permitted, no ruling pending. | Lean, stories |
| C-10 | Story 7: "Alice builds and submits … pays only the fee" while `sweep_needs_no_key` requires `keySigners = []`. Any real transaction paying a fee carries a key signature, so the theorem's literal hypothesis is never met on chain; the robust statement would be "no key of `a` or `b` is needed". | The step carries `keySigners = []` (fees are outside the model per `Channel.lean`'s "Not modelled"); the theorem is exhibited. The narrowness of `hkeys` is a candidate finding for the design owner. | goals vs story |
| C-11 | Story 9: mutual consent "halves the balance"; where the other 30 go is not modelled (`.mutual next` is any continuation). | Played as `mutual (some …)` with balance 30; the flow narration says only "becomes what both signed". | Lean |
| C-12 | Story 10's "each hop lands settled" uses "settled" as a landed transaction, not the Lean's `.settled` stage. | Omission with a note. | stories |
| C-13 | The Lean has no clock: `StepView.lower/upper` are the transaction's. Nothing requires `lower ≤ upper`. | The session keeps a slot as the default validity point (`[now, now]`); a story step may set `lower`/`upper` explicitly; the simulator does not add `lower ≤ upper`. | simulator |
| C-14 | The Lean has no ledger: `Tx` carries its channels. Two channels with one tag can coexist in a `Tx` (refused `duplicateChannel`), and `mutual` may produce a channel with any tag. | The ledger keeps one channel per tag (`invalid-state/ledger.duplicate-tag` at the boundary); a `mutual` whose result collides with another tag is refused at the simulator's layer with the Lean's `ok` recorded — no story does this. The driver folds the same ledger. Story 6's impostor (Carol's tag, Mallory's certificate key and payee) is played by a `seed.remove` + `add` swap on its branch: the transaction names only Alice's channel and the impostor, so the Lean cell is identical whether or not Carol's channel exists elsewhere. | simulator |
| C-15 | `Env.policy : ScriptId → Policy` is total; an unmentioned script's policy. | The finite table's default is `{destination := {tag 0, certKey 0, payer .key 0, payee .key 0, noticePeriod 0}, carveOut := 0, minSweep := 0}`: a destination whose payer is a key can never satisfy `landedIn`, so an unlisted script pins everything and can only be donated to. The driver builds `Env` the same way. | simulator, driver |
| C-16 | `noticePeriod` is a constant of each channel, not a parameter; the stories say "the notice period is 10". | `params.noticePeriod = 10` is page vocabulary only (the `+notice` button and composed moves); every seeded channel carries 10. | stories |
| C-17 | No story asserts `insufficientBalance`. | A fork added to story 4, "a draw the certificate admits but the balance cannot cover" (cert 150, draw 70 at balance 60). The stories file should gain it. | simulator |
| C-18 | Refusal names: the Lean names them (`inductive Refusal`), so the contract's "name the conjuncts" clause does not apply; the table maps each name to its decision sites both ways. `notAuthorised` covers eight sites (six `unless payer/payee ∈ signers`, two conjuncts of `mutual`); `wrongStage` six catch-alls. The simulator's own names are `invalid-nat`, `invalid-state`, `invalid-action`, `invalid-policy`, `invalid-tx` and `slot-regression` (page only). | — | Lean |
| C-19 | A draw of 0 is accepted (no `zeroAmount` on draw or settle); only `fund 0` is refused. | Shown by C-04's second step; the page offers it in free play. | Lean |
| C-20 | Story 1's wrong-tag fork needs a second channel of Alice's; story 1's Who names one channel. | The fork seeds Alice→Carol (tag 5) with a ≡ step, then Mallory presents the tag-1 certificate on it: the refusal is `certMismatch` before the signer is looked at, which is T5's point. | simulator |
| C-21 | What a lamp "shows": a theorem is proved for every step; nothing says which step exhibits it. | The exhibit rule per declaration is in `THEOREMS[].exhibit` and the properties' antecedents (`PROPERTIES` in `tally-core.mjs`); pinned as `expect.exhibits` on every transaction step of every branch. Rows range over the evaluated prefix of a transaction (`stepAll` stops at the first refusal). | simulator |
| C-22 | The theorem numbering: T19 was folded into T13 and never stated; the lemmas (`script_in_view`, `sweep_accepted`, `stepAll_ok_of_mem`, `exists_release_pos`, `policy_of_release`, `hasTag_iff`, `nodupTags_cons`, `nodupTags_ne`) have no T-number. | Lamps T1–T18, T20, T21 follow the register; the lemmas are lamps L1–L4. The page says T19 does not exist. `exists_release_pos` is **exhibits only** (both sides of the lemma come from the record's own list; no record can violate it). | register, simulator |
| C-23 | `drawnOf` is a `def` of the goals file, not a claim. | Transcribed and listed in `TRANSCRIBED_DEFS`; no checker row (the gate requires theorem rows for theorems and transcription entries for defs, both ways). | simulator |
| C-25 | `consents` reads the signers for a key and the view's `consents` for a script; the view still lists a script whose policy holds among the signers, but lists it in `consents` only when its policy's consent key signed. | Story 9's against-script fork pins the whole view: script 20 among the signers, absent from `consents`, the mutual refused; the narration says so. | Lean |
| C-29 | The Lean fixes `consentKey`'s role (the payee's cold key, the key that may rewrite the policy — D-018) but names no value. | Bob's script (20) consents by key 2, Carol's script (30) by key 3 — the cast's own keys, the stories' choice; every scenario seed and the driver's grids seed those values. | stories |
| C-26 | `mutualNotSolo` is checked before the view is built and after `nodupTags`; a batch that is both duplicate-tagged and carries a mutual is `duplicateChannel`. | The record carries `nodup` and `solo`; sub-steps are evaluated only when both pass (no view exists otherwise, so no per-step row is exhibited). The clause gate ties a `mutualNotSolo` refusal to `solo = false`. | Lean, simulator |
| C-27 | The audit's F02 and F04 witnesses were described to this seat in one line each; the audit report was not an input. | F02 is reconstructed as two script payees (20, 30) each drawing 3 and one fund of 3 into a channel of a third key payer that both policies name (`txgrid.f02.*`, refused `notAuthorised`; a solo variant likewise). F04 ("branching") is read as the `txFn` branch: a mutual solo by keys (accepted, with and without a continuation), inside a batch (`mutualNotSolo`), against a script payee and a script payer (`notAuthorised`). If the audit's F04 was something else, the corpus does not carry it. | coordinator, simulator |
| C-28 | A policy's `destination` is a full `Constants`; the page cannot compose one by hand beyond naming a channel already on the ledger. | The by-hand policy form takes a tag and pins that channel's constants; a destination that names no ledger channel is expressible only in a scenario file. | simulator |
| C-24 | No story releases through a script by `settle` (every sweep draws), so `releasedBy`'s settle arm is exercised by no story and by no clause. | Only the corpus constrains it: the driver's transaction grid carries a covered, an uncovered and a below-minimum settle-based release, and the trace gate's self-test seeds a core that ignores settles and requires the replay red on the uncovered cell (found by the scenario gate's self-test: that mutant survived every story-level check). A story of a settle-based sweep would be the stories file's to add. | simulator |

## Findings for the design owner (not folded into the Lean)

- **F-1 (from C-10).** `sweep_needs_no_key` requires `tx.keySigners = []`. On chain the fee payer always signs, so the statement is exhibited by no real transaction. A statement over `∀ k, k ∉ keys(a) ∪ keys(b)` — or over the view directly — would carry the intended guarantee. The Lean is unchanged; the story plays the literal hypothesis.
- **F-2 (from C-04).** Closed: the stories file now states the refusal and the zero re-presentation separately.
- **F-3 (from C-09).** Anyone can fund a script-payer channel with no key. Recorded as permitted; the design owner may want a ruling on whether a donation should require the script's policy to name a funder.
- **F-4 (from C-14).** `mutual next` can re-tag a channel onto an existing tag; the Lean's `nodupTags` only guards one transaction. Whether a ledger-level uniqueness is intended is not stated. The repair slice made `mutual` solo and key-only but did not touch the continuation's tag.
- **F-5 (from C-25).** `mutual_requires_both` and `mutual_ok_iff` state the same consent antecedent (`consents v payer ∧ consents v payee`) over the same accepting branch; the two lamps can never disagree. Not a defect; a register note.

## Campaign status

`lean/CHANNEL-MUTANTS.md` (33 rows after the repair slice, M28–M33 owned by the new theorems and by I8) says the mutation campaign over the Lean theorems is
**not run**. The lamps quote its rows as "expected to redden … (campaign not
run)"; nothing on the page claims a killed mutant.

## What the page does that the Lean does not

The ledger, the slot, the certificate inventory, the policy table as a session
value, the cast and their offers, the "needs" tags (read off the credentials
the steps carry), the challenge, and the narration words. Each is marked on the
page as the page's; the machine is `txFn` over the Lean `Tx` the page builds.
