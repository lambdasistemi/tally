# Security

The threat model, organized by the only question that matters: what can each party do unilaterally, and when?

## The debtor's powers

**Signing is not taking.** The debtor can promise without limit — a signature is bytes, and no validator sees off-chain certificates — but can extract nothing before expiry. The validator admits exactly two spend paths: creditor redemption (requires the ZK proof) and post-expiry refund (requires the deadline to have passed). There is no old state the debtor can broadcast, no rollback, no drain.

| Attack | Outcome |
|---|---|
| Over-promise (cap > locked) | Unpreventable, harmless if priced: certificate value is `min(cap, locked − redeemed)`. Covered part escrowed; excess is credit the creditor knowingly extends. |
| Dilute the pot (certs to other creditors) | **Structurally prevented**: the datum pins `user_id` at lock time. A certificate issued to anyone else is unredeemable against this pot, whatever it says. |
| Broadcast stale state | Does not exist — the debtor has no redemption path and the counter lives on-chain, monotone. |
| Race the expiry | Real but symmetric: a lazy creditor loses unredeemed claims at the deadline. Mitigation is a calendar entry, not cryptography. |

## The creditor's powers

**Redemption is exclusive to knowledge of `user_secret`** — and that requirement is forced, not chosen, by three independent facts:

1. **The debtor holds a copy of every certificate.** They signed them; copies also cross radio links and backups. Possession cannot define ownership when the adversary necessarily possesses. The ZK proof of the Poseidon preimage is the one thing the debtor, who knows everything else about the claim, cannot produce.
2. **There is no address to force payment to.** The creditor has no on-chain identity; the validator can only constrain outputs it can name. The key proof lets an anonymous party authorize payment to a fresh address, bound together with the specific TxOutRef so an intercepted proof cannot be re-targeted.
3. **Only the creditor can extend the commitment chain.** `S_old` and `r_old` are private inputs; the on-chain `commit(S, r)` is opaque without `r`. Partial redemptions are cryptographically serialized through the holder's private state.

Replay of the creditor's own transactions is dead by construction: each redemption consumes the state UTXO, so the TxOutRef a proof binds to no longer exists after use. The UTXO lifecycle is the nonce.

## The certificate reframe, applied

A certificate is a ceiling on a monotone cumulative counter, not a claim to an amount (see [Taxonomy](../taxonomy.md)). Hence:

- **Same certificate twice** — pays nothing twice: no headroom left under its ceiling, `S` never decreases.
- **Old certificate** — strictly dominated; submitting it can only extract less. A creditor with a stale cap cheats only themselves.
- **No revocation protocol** — the creditor keeps the highest cap; every older one is inert. This, plus the debtor's lack of any pre-expiry move, eliminates the watchtower entirely.

## The creditor's total obligation

Vigilance reduces to *sobriety at acceptance* and *one alarm clock*:

1. **Once, at open**: verify the lock exists, its value, that the datum names your `user_id`, that the expiry is acceptable. One chain read — afterwards the pot can only shrink by your own redemptions, so accepting pumps needs no further chain access.
2. **A calendar entry**: redeem before expiry.

Compare Lightning, where a revoked state can be broadcast at any moment and someone must be awake to punish it. The monotone-cap design removes that entire class.

## Inherited-power audit (differences from harvest)

harvest grants the shop master key a **revert**: rollback of pending entries, designed for device failure — safe there because shop and device are on the same side. In tally the funder *is* the adversary; a revert path would let the debtor undo settlements and would break the monotonicity argument above. **tally has no revert.** Any future validator change reintroducing a debtor-side rollback must be treated as a protocol break, not a feature.

## Residual risks, stated honestly

- **Unsecured excess.** Caps above collateral are trust, by explicit choice. The protocol makes the covered/uncovered boundary legible (`min(cap, locked − redeemed)`); it does not remove credit risk from credit.
- **Expiry cliff.** A creditor who sleeps through the deadline forfeits the unredeemed remainder to the refund path. Wallet software should treat expiry as a first-class alarm.
- **Secret loss.** Losing `user_secret` or the commitment randomness `(S, r)` forfeits the unredeemed claim — nothing is recoverable by design, since recoverability for the creditor would mean forgeability for someone else.
- **Privacy at the edges.** Redemption amounts and timing are public; a debtor who pumps in identifying patterns, or a creditor who consolidates payouts, can weaken their own anonymity. The protocol protects the caps and the identity link, not traffic analysis.
