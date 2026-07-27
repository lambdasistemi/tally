# tally

**Private credit channels for Cardano** — collateralized promissory notes as unidirectional payment channels, with ZK-anonymous creditors.

## The idea in one paragraph

A debtor locks collateral in a validator and signs, off-chain, a series of certificates granting a single anonymous creditor an ever-increasing spending ceiling. Each new certificate is one signature — free, instant, private. The creditor redeems on-chain whenever they choose, partially or fully, against the locked collateral; the ledger tracks cumulative redemption in a single state-thread UTXO, so old certificates are harmless and replay is impossible. After an expiry deadline, the debtor reclaims whatever was never claimed.

The result is an instrument traditional finance doesn't quite have: **private, incrementally fundable, partially redeemable debt with no revocation problem** — a tipping stream, a running tab, a revolving credit line against escrow, all in one construction.

## Lineage

tally is a sibling of [harvest](https://github.com/lambdasistemi/harvest), the ZK voucher system for shop coalitions. It reuses harvest's cryptographic core — EdDSA-Poseidon cap certificates verified inside a Groth16 proof over BLS12-381 — and strips away the coalition machinery: no trie, no MPFS, no reificator hardware. One lock, one creditor, one state thread. The [taxonomy](taxonomy.md) page traces how the design was carved out of harvest and why it is a credit channel rather than a voucher, a payment channel, or a bond.

## Prior art

Functionally, tally is a **clone of [subbit.xyz](https://subbit.xyz/)** — independently re-derived, then verified against their [ADRs and validator source](https://github.com/kompact-io/subbit-xyz). Payer locks funds, payee holds monotone off-chain IOUs, partial on-chain settlement against a counter in the channel datum: subbit had the same design first and has working Aiken code, per-channel currency support (including stablecoins), and batched settlement. tally's additions are study material on that shape — the Groth16 cap-privacy variant, the explicit unsecured credit tranche above collateral, and an adversarial design review — not a competing implementation.

## Reading map

| Page | Question it answers |
|---|---|
| [Taxonomy](taxonomy.md) | What *is* this instrument — and what is it deliberately not? |
| [Semantics](protocol/semantics.md) | Precise definitions: actors, certificates, operations |
| [Lifecycle](protocol/lifecycle.md) | Walkthrough from lock to refund, with every transaction |
| [Security](protocol/security.md) | Threat model: what each party can and cannot do |
| [On-chain](architecture/on-chain.md) | The validator: state thread, datum, spend paths |
| [Cryptography](architecture/cryptography.md) | What carries over from harvest's circuit, what falls away |

## Status

Design study — and likely to remain one. Given subbit covers the base functionality with working code, this repository will probably stay documentation: a place where the credit-channel design space (privacy, uncovered credit, security analysis) is worked out in the open. The roadmap lives in the repository milestones.
