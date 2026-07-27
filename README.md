# tally

> [!WARNING]
> ## ⚠️ This is an experiment — and functionally a subbit clone
>
> tally is a **design study**, not a product, and it will **probably remain
> documentation only**. There is no implementation, no audit, and no security
> guarantee of any kind. The specification is known to be **not
> implementation-ready**: an adversarial design review has identified open
> blockers (channel binding, refund authority, min-UTxO dust, trusted-setup
> governance, and more — see the
> [issues](https://github.com/lambdasistemi/tally/issues)).
>
> **Do not use any part of this design to move real funds.**

## Prior art: subbit.xyz

In terms of functionality, tally is a **clone of [subbit.xyz](https://subbit.xyz/)**
([kompact-io/subbit-xyz](https://github.com/kompact-io/subbit-xyz)) —
independently re-derived, then verified against their published ADRs and
validator source. The core is the same design: a unidirectional two-party
channel where the payer locks funds on-chain, hands the payee monotonically
increasing signed IOUs off-chain for free, and the payee partially settles
on-chain against a cumulative counter kept in the channel datum. Subbit had it
first, has working Aiken code, supports per-channel currencies (including
stablecoins), and batches many channel settlements into one transaction. Kudos
to them — if you want to *use* this design, use subbit.

What tally adds is study material on top of that shape, not a competing
implementation: an optional Groth16 variant hiding the credit ceiling at
redemption, an explicit treatment of caps *above* collateral as a priced
unsecured credit tranche, and an adversarial design review of the whole
construction.

---

Private credit channels for Cardano — collateralized promissory notes as unidirectional payment channels, with ZK-anonymous creditors.

Design documentation: https://lambdasistemi.github.io/tally/
