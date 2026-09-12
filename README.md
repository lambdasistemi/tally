# tally

> [!WARNING]
> **A design study, not a product.** There is no on-chain code, no audit of the
> statements, and no security guarantee of any kind. Do not use any part of this
> design to move real funds.

A pre-funded settlement account between a **payer** and a **payee** on Cardano:
the payer funds it once, certifies spend off-chain for free, and the payee draws
against the balance whenever it likes. The design is stated in Lean 4, twenty
guarantees are proved theorems, and the simulator on the site is built from that
Lean alone.

Documentation, stories, the Lean design and the simulator:
https://lambdasistemi.github.io/tally/

## Prior art

Functionally this is a clone of [subbit.xyz](https://subbit.xyz/)
([kompact-io/subbit-xyz](https://github.com/kompact-io/subbit-xyz)) —
re-derived, then verified against their ADRs and validator source. Subbit had
it first and has working Aiken; if you want to *use* the design, use subbit.
What this study adds: a Lean model with proofs, a vocabulary (spend certificate,
not IOU), the payee as a credential so a script policy can collect while the
payee's key stays cold, and the private-caps variant.

## Layout

```
lean/Tally/Channel.lean       the machine
lean/Tally/ChannelGoals.lean  the theorems (all proved)
lean/CHANNEL-MUTANTS.md       one mutant per guard
docs/                         the site: stories, protocol, design, registers
simulator/                    the simulator built from the Lean, and its gates
```

## Build

```sh
nix develop -c just ci        # lake build, presentation gate, mkdocs --strict
nix develop -c just serve-docs
```
