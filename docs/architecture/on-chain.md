# On-chain

One validator, one UTXO per channel, two spend paths. The design principle throughout: everything the validator cannot verify must be priced by the creditor off-chain; everything it can verify is enforced structurally.

## The state thread

In eUTxO the only way to touch locked value is to consume the UTXO holding it — so partial redemption is a *spend-and-replace*, not a withdrawal:

```
open tx:        debtor ──► [tally script: 100 ADA,
                            datum {user_id, debtor_pk, commit(0,r₀), expiry}]

redemption tx:  consumes [tally script: 100, commit(S_old)]
                ├──► d ADA to a fresh creditor address
                └──► [tally script: 100−d, datum {…, commit(S_new,r'), expiry}]

refund tx:      consumes [tally script: remainder]  (after expiry)
                └──► remainder to debtor
```

Two properties fall out of the pattern for free:

- **Replay protection.** Every spend consumes the state UTXO and mints a new one; the TxOutRef changes each round. A redemption proof binds the specific TxOutRef it consumes, so a used (or intercepted) proof is dead — the input it names no longer exists. No nonce machinery.
- **Serialization.** Only one transaction can consume the current state UTXO, so the commitment chain `commit(S₀) → commit(S₁) → …` is linearized by the ledger itself. The counter cannot fork; double-spend prevention is structural, not tracked.

The cost of a state thread is contention — one update per transaction, strictly sequenced. For a two-party channel this is irrelevant: only the creditor advances it, and the debtor touches it once at expiry. (This is exactly the problem harvest *does* have with its coalition-wide trie-root UTXO, and why it needs MPFS to serialize settlement requests. One lock per channel dissolves it.)

## Datum

| Field | Fixed at | Meaning |
|---|---|---|
| `user_id` | open | The only pseudonym that can ever redeem — dilution is impossible |
| `debtor_pk` | open | EdDSA key cap certificates must verify against |
| `commit(S, r)` | advances per redemption | Cumulative-redemption commitment; opaque without the creditor's `r` |
| `expiry` | open | Boundary between the two spend paths |

The lock's *value* needs no datum field — the UTXO carries it natively.

## Spend path 1: redemption (before expiry)

The validator checks:

1. **Groth16 proof** valid against the verification key, with public inputs `(d, commit_S_old, commit_S_new, user_id, debtor_pk, pk_c)` — and `commit_S_old`, `user_id`, `debtor_pk` must equal the datum's values. The proof internally enforces the cap signature, the counter arithmetic, and the range check (see [Cryptography](cryptography.md)).
2. **Ed25519 outer signature** (`VerifyEd25519Signature` builtin) by `pk_c` over `(TxOutRef ‖ payout_address ‖ d)`, with the named TxOutRef among this transaction's inputs — binding proof to transaction, amount, and destination.
3. **Payout**: an output of `d` to the signed address.
4. **Continuation**: an output at the own script address with value `locked − d` and datum updated only in the commitment field — *unless* `d` exhausts the pot, in which case no continuation is required and the channel terminates.
5. **Validity range** entirely before `expiry`.

## Spend path 2: refund (after expiry)

1. Transaction signed by the debtor's Cardano key.
2. Validity range entirely after `expiry`.

No proof, no constraints on outputs — the remainder is the debtor's.

## What the validator deliberately does not check

- **Cap versus collateral.** Enforcing `cap ≤ locked` is impossible (caps are off-chain) and unnecessary (the creditor prices the excess). The validator's job ends at making the covered part seizable.
- **Anything about certificates it never sees.** Pumps are invisible to the chain by design; only their *ceiling effect* surfaces, inside the proof, at redemption.
- **No third path.** In particular, no debtor-side revert (see [Security](../protocol/security.md)) and no governance/upgrade hook — a channel's rules are fixed at open, which is what makes the creditor's one-time verification sufficient.
