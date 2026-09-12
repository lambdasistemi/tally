# Channel mutant ledger

One mutant per guard or effect site of `Tally/Channel.lean`, the theorem that
owns it, and the campaign's result. These are the creator's claims; the
independent audit runs them. A theorem no mutant reddens constrains nothing.

Campaign status: rows M01–M27 were executed by the audit of 2026-09-12 (seat 2,
report sha256 `0e94e23c…`) on SHA `46c7662`: 25 killed by their owner, M26
killed by `sweep_with_key` rather than the theorem first listed, M27 killed by
nothing — both corrected below, M28–M33 added for the repair. The corrected
ledger was re-run by seat 3 (Grok 4.6, report sha256 `49983bf3…`) on
`3fd76e7`: M01–M32 kill their named owner; M33 is not a compile-valid
single-atom mutant (`destination : Constants` cannot become a list without
changing types) and stands as a note, not a row.

## `stepFn`

| # | site | mutant | expected to redden |
|---|---|---|---|
| M01 | `fund`: `n = 0` | drop the guard | `fund_only_funds` |
| M02 | `fund`: `payer ∈ signers` | check `payee` | `payer_steps_require_payer` |
| M03 | `fund`: effect | also set `stage := .active 0` | `fund_only_funds`, `drawn_monotone` |
| M04 | `draw`: `cert.binds` | drop the check | `cert_wrong_tag_refused` |
| M05 | `draw`: `cert.spent < d + n` | `cert.spent + 1 < d + n` | `draw_bounded_by_cert`, `stale_cert_moves_nothing` |
| M06 | `draw`: `c.balance < n` | drop the guard | `draw_no_premium` (saturating subtraction breaks the equality) |
| M07 | `draw`: `payee ∈ signers` | check `payer` | `draw_requires_payee` |
| M08 | `draw`: counter effect | keep `d` | `draw_no_premium` |
| M09 | `draw`: balance effect | keep `balance` | `draw_no_premium` |
| M10 | `notice`: period guard | drop the guard | `notice_respects_period` |
| M11 | `notice`: `payer ∈ signers` | check `payee` | `payer_steps_require_payer` |
| M12 | `notice`: effect | set `underNotice 0 t` | `drawn_monotone` |
| M13 | `settle`: `cert.spent < d + n` | off by one | `settle_bounded` |
| M14 | `settle`: stage effect | stay `underNotice` | `settle_bounded` |
| M15 | `settle`: `payee ∈ signers` | check `payer` | `draw_requires_payee` |
| M16 | `withdraw`: stage | accept from `active` | `withdraw_only_after_settle` |
| M17 | `reclaim`: `lower < noticeEnds` | drop the guard | `reclaim_not_early` |
| M18 | `reclaim`: stage | accept from `active` | `reclaim_not_early` |
| M19 | `mutual`: both signers | require the payer only | `mutual_requires_both` |
| M20 | any step: constants | `notice` rewrites `payee` | `constants_preserved` |

## Transactions and policy

| # | site | mutant | expected to redden |
|---|---|---|---|
| M21 | `txFn`: `nodupTags` | drop the check | `no_serial_hop` |
| M22 | `policyHolds`: coverage bound | `+ carveOut + 1` | `pinned_destination` |
| M23 | `policyHolds`: minimum | drop the `minSweep` disjunct | `min_sweep_enforced` |
| M24 | `view`: script filter | include every mentioned script | `pinned_destination`, `min_sweep_enforced` |
| M25 | `view`: keys | drop `keySigners` from the view | `sweep_with_key` |
| M26 | `view`: credentials | map keys to `.script` | `sweep_with_key` (audit F08: `key_payee_needs_key` survives vacuously) |
| M27 | `releasedBy`: settle | ignore settles | `script_release_bounded` (audit F08: `pinned_destination` measured the mutated quantity and survived) |
| M28 | `SpendCert.binds`: key half | drop `cert.key = k.certKey` | `cert_wrong_key_refused` (audit F05) |
| M29 | `landedIn`: destination identity | compare tags instead of full constants | `sweep_needs_no_key` stays green; the impostor witness of audit F01 is refused only under full identity — owned by `I8`/story 6 impostor fork, and by `pinned_destination` on the impostor transaction |
| M30 | `landedIn`: payer is the script | drop `c.consts.payer = .script s` | audit F02 witness: one fund satisfying two policies — no single theorem; the F02 witness is kept as a refused regression in the simulator |
| M31 | `mutual`: consent | let a script consent when its credential is in `signers` (policy holding) | `mutual_needs_consent` (audit F03) |
| M34 | `view`: consents | list every mentioned script as consenting, ignoring `consentKey` | `mutual_needs_consent` |
| M35 | `consents`: script arm | `True` | `mutual_needs_consent`, `mutual_ok_iff` |
| M32 | `txFn`: solo mutual | drop the `mutualNotSolo` guard | `txFn_ok_iff` (audit F07) |
| M33 | `Policy.destination` | a list of destinations | `sweep_needs_no_key`'s hypothesis shape; the F04 branching witness is refused by construction |
