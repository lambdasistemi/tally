# The Lean design

## Who wants this

A reviewer who cannot read Lean and wants to know what is proved anyway; a reviewer who can and wants to know where to look; anyone deciding whether to trust a green build. This page says what the artifacts are, how they fit, and what has **not** been done.

## The artifacts and how they fit

```mermaid
flowchart LR
    R[rulings<br/>decisions register] --> M[lean/Tally/Channel.lean<br/>the machine]
    M --> G[lean/Tally/ChannelGoals.lean<br/>twenty theorems]
    G --> L[theorem register]
    M --> Mu[mutant ledger]
    M --> S[simulator<br/>built from the Lean alone]
    G --> S
    S --> D[this site]
    L --> D
```

The rulings are recorded verbatim in the [decisions register](decisions.md); the machine's doc comments cite them. The theorem surface is listed in the [theorem register](theorems.md), one row per Lean declaration, and the [mutant ledger](https://github.com/lambdasistemi/tally/blob/main/lean/CHANNEL-MUTANTS.md) names one mutant per guard with the theorem expected to catch it. The [simulator](../simulator.md) transcribes `stepFn` and keeps one checker per theorem.

## Vocabulary

The Lean module header fixes the words, and every page on this site uses them. The mapping to subbit's terms is in the [vocabulary](../taxonomy.md).

## The machine

`stepFn : StepView → Channel → Step → Except Refusal (Option Channel)` is the authoritative definition: a step sees the satisfied credentials and the validity bounds, and returns the continuing channel, nothing (off the ledger), or a named refusal. `txFn` folds a list of `(channel, step)` under one view and refuses a tag named twice. A script credential enters the view when `policyHolds` — coverage by pinned destinations plus carve-out, and the minimum sweep — is true for the whole transaction.

What the model does not contain, stated in the file: signature verification, currency, the min-utxo floor, fees, Defer/Main mechanics, and where reclaimed value goes.

## What is proved

Twenty theorems, grouped:

| group | guarantees | Lean names |
|---|---|---|
| value and counter | a draw records exactly what left; the certificate is the ceiling; the counter never decreases; a stale certificate moves nothing; a wrong tag is refused first; constants are preserved; a fund only funds; settle is the last draw | `draw_no_premium`, `draw_bounded_by_cert`, `drawn_monotone`, `stale_cert_moves_nothing`, `cert_wrong_tag_refused`, `constants_preserved`, `fund_only_funds`, `settle_bounded` |
| authorisation | only the payee draws and settles; only the payer funds, gives notice, withdraws and reclaims; mutual needs both | `draw_requires_payee`, `payer_steps_require_payer`, `mutual_requires_both` |
| notice | notice cannot be shortened; reclaim waits for the notice to end; withdraw waits for settlement | `notice_respects_period`, `reclaim_not_early`, `withdraw_only_after_settle` |
| the delegated payee | the keyless sweep is accepted; proceeds land in pinned destinations; a non-zero draw meets the minimum; one hop per transaction; a key payee still needs its key; the key-signed sweep is accepted today | `sweep_needs_no_key`, `pinned_destination`, `min_sweep_enforced`, `no_serial_hop`, `key_payee_needs_key`, `sweep_with_key` |

Build receipt, 2026-09-12: `lake build` green; zero `sorry`; `#print axioms` on every theorem lists only `propext` and `Quot.sound`.

## What is not done, plainly

- **No independent statement audit.** The statements and the proofs were written by one seat. A proved theorem that states the wrong thing is worse than none; the audit that catches that has not run.
- **No mutation campaign.** The mutant ledger is a set of claims; none has been executed against a scratch copy.
- **The simulator's clarity measurement is weakened.** The simulator seat never saw the design conversation, but it is the same model family as the Lean's author, in the same session. Its clarity record says so in its first lines.
- **Two rulings are design-owner proposals**, not the operator's words: the notice-based lifecycle replacing the fixed expiry, and the two-word vocabulary for the two tranches. They are marked in the register.

## Reproducing

```sh
nix develop -c just lean-build     # lake build
nix develop -c just lean-axioms    # clean build, then #print axioms
nix develop -c just ci             # everything, as CI runs it
```
