# The Lean design

## Who wants this

A reviewer who cannot read Lean and wants to know what is proved anyway; a reviewer who can and wants to know where to look; anyone deciding whether to trust a green build. This page says what the artifacts are, how they fit, and what has **not** been done.

## The artifacts and how they fit

```mermaid
flowchart LR
    R[rulings<br/>decisions register] --> M[lean/Tally/Channel.lean<br/>the machine]
    M --> G[lean/Tally/ChannelGoals.lean<br/>twenty-three theorems<br/>ChannelInversions.lean: eight inversions]
    G --> L[theorem register]
    M --> Mu[mutant ledger]
    M --> S[simulator<br/>built from the Lean alone]
    G --> S
    S --> D[this site]
    L --> D
```

The rulings are recorded verbatim in the [decisions register](decisions.md); the machine's doc comments cite them. The theorem surface — and the eight accepting inversions in `ChannelInversions.lean`, one `iff` per step kind and one for the transaction — is listed in the [theorem register](theorems.md), one row per Lean declaration, and the [mutant ledger](https://github.com/lambdasistemi/tally/blob/main/lean/CHANNEL-MUTANTS.md) names one mutant per guard with the theorem expected to catch it. The [simulator](../simulator.md) transcribes `stepFn` and keeps one checker per theorem.

## Vocabulary

The Lean module header fixes the words, and every page on this site uses them. The mapping to subbit's terms is in the [vocabulary](../taxonomy.md).

## The machine

`stepFn : StepView → Channel → Step → Except Refusal (Option Channel)` is the authoritative definition: a step sees the satisfied credentials and the validity bounds, and returns the continuing channel, nothing (off the ledger), or a named refusal. `txFn` folds a list of `(channel, step)` under one view, refuses a tag named twice, and refuses a mutual that is not the sole channel step. A script credential enters the view when `policyHolds` — coverage by the one pinned destination plus carve-out, and the minimum sweep — is true for the whole transaction; a script consents to a mutual only through the consent key its policy names.

What the model does not contain, stated in the file: signature verification, currency, the min-utxo floor, fees, Defer/Main mechanics beyond the solo-mutual rule, policy provenance, the unsecured tranche, and where reclaimed value goes. The file also names the three places where it is stricter than subbit's validator.

## What is proved

Twenty-three theorems and eight inversions, grouped:

| group | guarantees | Lean names |
|---|---|---|
| value and counter | a draw records exactly what left; the certificate is the ceiling; the counter never decreases; a stale certificate moves nothing; a wrong tag or a wrong key is refused first; constants are preserved; a fund only funds; settle is the last draw | `draw_no_premium`, `draw_bounded_by_cert`, `drawn_monotone`, `stale_cert_moves_nothing`, `cert_wrong_tag_refused`, `cert_wrong_key_refused`, `constants_preserved`, `fund_only_funds`, `settle_bounded` |
| authorisation | only the payee draws and settles; only the payer funds, gives notice, withdraws and reclaims; mutual needs the consent of both, and a script consents only by its consent key | `draw_requires_payee`, `payer_steps_require_payer`, `mutual_requires_both`, `mutual_needs_consent` |
| notice | notice cannot be shortened; reclaim waits for the notice to end; withdraw waits for settlement | `notice_respects_period`, `reclaim_not_early`, `withdraw_only_after_settle` |
| the delegated payee | the keyless sweep is accepted; what is released and what actually leaves land in the pinned destination; a non-zero draw meets the minimum; one hop per transaction; a key payee still needs its key; the key-signed sweep is accepted today | `sweep_needs_no_key`, `pinned_destination`, `script_release_bounded`, `min_sweep_enforced`, `no_serial_hop`, `key_payee_needs_key`, `sweep_with_key` |
| inversions | the exact acceptance condition and result of every step kind and of a transaction | `fund_ok_iff`, `draw_ok_iff`, `notice_ok_iff`, `settle_ok_iff`, `withdraw_ok_iff`, `reclaim_ok_iff`, `mutual_ok_iff`, `txFn_ok_iff` |

Build receipt, 2026-09-12: `lake build` green; zero `sorry`; `#print axioms` on every theorem lists only `propext` and `Quot.sound`.

## What the first audit found

An independent Codex seat audited the first candidate — statements, inversions, proofs, rulings coverage, the listed mutants, and the model against subbit's source. Every theorem was proved; eight findings came back, all repaired here: the destination was pinned by tag only, so an impostor channel with the same tag could collect and one fund could satisfy two policies; a list of destinations where the ruling says one; a satisfied policy could consent to a mutual, so a payer alone could terminate a script-payee channel; the certificate's key binding had no theorem; no accepting inversions were authored; the "is subbit's validator" claim was stronger than the source; and two listed mutants were owned by the wrong theorem. The audit report is retained under the ticket's runtime root.

## What is not done, plainly

- **Three audits have run, none on the simulator.** The Lean surface was audited by Codex (findings, repaired), by Grok on the repair (pass), and by Grok on the consent-key delta (pass). Every pass names its limits in the register.

- **The re-audit passed, with two named limits.** A second seat (Grok 4.6) re-audited the repaired model with a fresh blind readback: every prior finding was re-witnessed and is refused by the current machine; 32 of 33 listed mutants kill their owner. The limits it recorded: the mutant that maps keys to scripts kills the key-signed sweep but leaves *a key payee still needs its key* vacuously true — only the auditor's own instrument kills that theorem; and the list-of-destinations mutant is a type-level change that cannot compile, so it stands as a note rather than a killed row.
- **No simulator audit has run.** The simulator was built from the Lean and follows it; its transcription, gates and clarity record have not been independently audited.
- **The simulator's clarity measurement is weakened.** The simulator seat never saw the design conversation, but it is the same model family as the Lean's author, in the same session. Its clarity record says so in its first lines.
- **Two rulings are design-owner proposals**, not the operator's words: the notice-based lifecycle replacing the fixed expiry, and the two-word vocabulary for the two tranches. They are marked in the register.

## Reproducing

```sh
nix develop -c just lean-build     # lake build
nix develop -c just lean-axioms    # clean build, then #print axioms
nix develop -c just ci             # everything, as CI runs it
```
