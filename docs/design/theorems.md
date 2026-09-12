# Theorem register

Machine-facing register of `lean/Tally/ChannelGoals.lean` and
`lean/Tally/ChannelInversions.lean`. One row per declaration; the simulator
keeps one checker per row keyed by the exact Lean name. Gaps in the numbering
are deliberate: T19 was folded into T13 when T13 was strengthened to derive
the stage, and is not a missing theorem.

Status on 2026-09-12: every row **PROVED** — `lake build` green, zero `sorry`,
`#print axioms` lists only `propext` and `Quot.sound`. Two independent audits:
Codex `gpt-6-astra` (seat 2, report sha256 `0e94e23c…`) on SHA `46c7662`
returned 20/20 proved and eight findings, repaired by T22–T24, I1–I8 and the
`Policy` change; Grok 4.6 (seat 3, report sha256 `49983bf3…`) re-audited the
repaired SHA `3fd76e7` with a second blind readback and returned **AUDIT-PASS**:
31 proved, every prior finding closed by executed witnesses, 32 of 33 listed
mutants kill their owner (M33 is a type-level change that does not compile),
T17 killed only by the auditor's own instrument. The consent-key ruling
(D-018) then changed T11, T23, T24 and I7 and the `Policy`/`StepView` shapes;
Grok 4.6 (seat 4, report sha256 `4d1449d0…`) audited that delta on `ca67932`
with a third blind readback of the ten changed declarations and returned
**AUDIT-PASS**: the mutual-escape witness refused and its consented variant
accepted, the three consent mutants reddening T24, the 21 unchanged
declarations byte-identical and rebuilt.

| id | Lean name | guarantee | ruling | killing mutant |
|---|---|---|---|---|
| T1 | `draw_no_premium` | A draw advances the counter by exactly the value that left the balance. | D-008 | record `d` instead of `d + n`; leave the balance untouched; drop the balance guard |
| T2 | `draw_bounded_by_cert` | After a draw the counter does not exceed the certified figure. | D-002 | off-by-one in `cert.spent < d + n` |
| T3 | `drawn_monotone` | No continuing non-mutual step decreases the counter. | D-002 | fund resets the counter |
| T4 | `stale_cert_moves_nothing` | A certificate already fully drawn yields a draw of zero. | D-003 | drop the ceiling guard |
| T5 | `cert_wrong_tag_refused` | A certificate for another tag is refused as `certMismatch` before anything else. | D-003 | drop the tag half of `binds` |
| T6 | `constants_preserved` | Every continuing non-mutual step keeps the constants. | subbit `constants.md` | notice rewrites the payee |
| T7 | `fund_only_funds` | A fund keeps the stage, strictly increases the balance, and refuses zero. | issue #4 | drop the zero guard; touch the stage |
| T8 | `settle_bounded` | Settle is bounded by the certified remainder and leaves the channel settled. | subbit `lifecycle.md` | off-by-one; leave the channel under notice |
| T9 | `draw_requires_payee` | Draw and settle require the payee credential among the signers. | subbit `auth.md` | check the payer instead |
| T10 | `payer_steps_require_payer` | Fund, notice, withdraw and reclaim require the payer credential. | subbit `auth.md` | check the payee instead |
| T11 | `mutual_requires_both` | A mutual step requires the consent of both participants: a key by signing, a script by its consent key. | subbit `mutual-txs.md`, D-018 | require one |
| T12 | `notice_respects_period` | The notice ends no sooner than the notice period past the transaction's upper bound. | subbit `close.ak` | drop the guard |
| T13 | `reclaim_not_early` | Reclaim is accepted only from a channel under notice whose notice ended before the transaction's lower bound. | subbit `elapse.ak` | drop the guard; accept from `active` |
| T14 | `sweep_needs_no_key` | The sweep is accepted with no key signature when both sides are the same script and its policy holds. | D-004, D-005 | require a key for scripts |
| T15 | `pinned_destination` | What a script payee's channels release is covered by what lands in its destination plus the carve-out. | D-006, D-008 | widen the bound by one; include scripts in the view without their policy |
| T16 | `no_serial_hop` | A channel funded in a transaction is not drawn in the same transaction. | one utxo at tip | drop the tag-uniqueness check |
| T17 | `key_payee_needs_key` | A key payee's draw needs that key among the signers; policies stand in for scripts only. | D-009 | treat every key credential as satisfied |
| T18 | `withdraw_only_after_settle` | Withdraw is accepted only from a settled channel. | subbit `end.ak` | accept from `active` |
| T20 | `min_sweep_enforced` | A non-zero draw through a script payee meets the policy's minimum sweep. | D-006 (griefing) | drop the minimum |
| T21 | `sweep_with_key` | The key-signed sweep — draw from one channel, fund another, one signature — is accepted; the baseline that needs no protocol change. | story 0 | drop keys from the view; map keys to scripts |
| T22 | `cert_wrong_key_refused` | A certificate signed by another key is refused as `certMismatch` before anything else. | D-003, subbit `auth.md` | drop the key half of `binds` (audit F05) |
| T23 | `script_release_bounded` | In an accepted mutual-free transaction, the balance that actually left a script payee's channels is covered by what landed in its destination plus the carve-out. | D-006, D-008 | ignore settles in the release accounting (audit F08/M27) |
| T24 | `mutual_needs_consent` | In an accepted transaction, a mutual on a channel with a script participant carries that script's consent key among the key signers; a policy holding is never consent. | D-018 | let a satisfied policy stand in for consent (audit F03); ignore the consent key |
| I1 | `fund_ok_iff` | Exact acceptance condition and result of `fund`. | audit F06 | any guard dropped or effect changed |
| I2 | `draw_ok_iff` | Exact acceptance condition and result of `draw`. | audit F06 | as above |
| I3 | `notice_ok_iff` | Exact acceptance condition and result of `notice`. | audit F06 | as above |
| I4 | `settle_ok_iff` | Exact acceptance condition and result of `settle`. | audit F06 | as above |
| I5 | `withdraw_ok_iff` | Exact acceptance condition and result of `withdraw`. | audit F06 | as above |
| I6 | `reclaim_ok_iff` | Exact acceptance condition and result of `reclaim`. | audit F06 | as above |
| I7 | `mutual_ok_iff` | Exact acceptance condition and result of `mutual`: both participants consent (key by signature, script by consent key). | audit F06, D-018 | as above |
| I8 | `txFn_ok_iff` | Exact acceptance condition of a transaction: no repeated tag, a mutual only solo, every step accepted under the shared view. | audit F06, F07 | drop the solo-mutual guard |

Lemmas without a register number (`consents_key`, `consents_script`, `not_mutual_of_isMutual_false`, `script_in_view`,
`sweep_accepted`, `stepAll_ok_of_mem`, `stepAll_of_txFn`,
`exists_release_pos`, `policy_of_release`, `released_eq_releasedBy`,
`releasedAll_eq_drawn`, `hasTag_iff`, `nodupTags_cons`, `nodupTags_ne`) are
proof infrastructure; the simulator lists them as lamps L1–L4.
