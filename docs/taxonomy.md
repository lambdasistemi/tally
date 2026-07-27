# Taxonomy

What tally is, arrived at by elimination. Each row is a question the design had to answer; the answers carve the instrument out of its neighbors.

## Not a loyalty voucher

harvest's cap certificates award *spending rights* as a gift — the shop extends discount credit to a customer, no money is owed, nothing backs the promise beyond the shop's willingness to honor it at the till. tally inverts the value flow: the certificate signer is a **debtor**, the holder is a **creditor**, and the promise is backed by on-chain collateral the creditor can seize unilaterally. Same certificate format, opposite economics.

## Not a classic payment channel

Mechanically tally *is* a unidirectional (Spilman-shaped) channel: lock, sign increasing states off-chain, close on-chain. Two properties push it from *payment* into *credit* territory:

1. **The off-chain state is an IOU ceiling, not a balance reassignment.** In a classic channel every signed state re-divides money already fully locked; no one is ever owed anything uncovered. A tally cap may legitimately exceed the collateral — the creditor values it at `min(cap, locked − redeemed)` and knowingly carries the uncovered remainder as trust. That uncovered slice is literally credit.
2. **Partial redemption keeps the relationship open.** A classic close is terminal; a tally creditor draws down and the debt relationship continues — a revolving line against partial collateral, not a payment split.

## Not a bond

The value now flows the right way for debt — debtor, creditor, collateral — but two properties still separate tally from a bond, and they are precisely the definitional ones:

1. **A bond is a commitment to future payments; tally is a series of voluntary ones.** A bond's entire schedule — coupons, principal, dates — binds at issuance. A tally debt exists certificate by certificate: nothing obliges the debtor to ever pump again. That makes it a *payment* instrument (an IOU that grows as the debtor chooses to pay), not a *credit* instrument the holder can price. This gap is closable within the design: make the validator enforce `cap(t)` as a function of time at lock — accrual on schedule, no signatures. Locked principal + scheduled accrual + deadline is economically a zero-coupon bond's shape.
2. **A bond is negotiable; tally is identity-bound.** The claim is welded to the creditor's `user_secret` — spendable, not sellable. This is structural, not incidental: the Groth16 machinery earns its keep exactly when the claim is private and personal, and those are the properties a secondary market must destroy. A tradeable claim wants ownership keyed to something reassignable (a UTXO, an NFT), at which point plain datums suffice and the ZK identity layer is dead weight.

The cleanest summary: **a bond is a term deposit plus a secondary market.** tally can reach the term deposit with one validator change (scheduled caps); the secondary market is the part this construction is constitutionally built to prevent.

## What it is

| Layer | Classification |
|---|---|
| Instrument | Collateralized promissory note (scheduled-cap variant: private fixed-term deposit) |
| Mechanism | Unidirectional credit channel with partial settlement |
| Privacy | ZK-anonymous creditor — a pseudonym with no on-chain address |

## The certificate reframe

The load-bearing conceptual move, from which the security properties fall out: **a certificate is not a claim to an amount — it is a ceiling on a cumulative counter.**

All certificates signed for the same `user_id` bound the *same* monotone on-chain counter `S`. Redemption doesn't "cash a certificate"; it proves `S_new = S_old + d ≤ cap` and advances `S`. Consequences:

- Replaying a certificate pays nothing twice — there is no headroom left under its ceiling and `S` never decreases.
- An old certificate is strictly dominated, never dangerous — lower cap, lower ceiling. A creditor who submits a stale one cheats only themselves.
- No revocation mechanism is needed, ever — the creditor rationally keeps and submits only the highest cap. This is what eliminates the watchtower.
