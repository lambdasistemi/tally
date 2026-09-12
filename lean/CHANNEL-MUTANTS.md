# Channel mutant ledger

One mutant per guard or effect site of `Tally/Channel.lean`, the theorem that
owns it, and the campaign's result. These are the creator's claims; the
independent audit runs them. A theorem no mutant reddens constrains nothing.

Campaign status: **not run**. The rows say which theorem is expected to fail
under each mutant; none has been executed against a scratch copy yet.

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
| M26 | `view`: credentials | map keys to `.script` | `key_payee_needs_key` |
| M27 | `releasedBy`: settle | ignore settles | `pinned_destination` (a settle-only sweep escapes the bound) |
