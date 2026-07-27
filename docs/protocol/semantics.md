# Semantics

Precise definitions for every term in the protocol. Each definition is self-contained.

## Primitive concepts

**Field element**
:   An integer in the BLS12-381 scalar field.

**Commitment**
:   `commit(v, r) = Poseidon(v, r)` — a binding, hiding hash of value `v` with randomness `r`. Given the commitment, no one can determine `v` without `r`; given `v` and `r`, anyone can verify it.

**Creditor secret** (`user_secret`)
:   A random field element chosen once by the creditor. Never leaves their device. The creditor's entire identity derives from this value.

**Creditor ID** (`user_id`)
:   `user_id = Poseidon(user_secret)` — the creditor's public pseudonym. Appears in certificates and in the channel datum. Cannot be reversed to recover the secret, and resolves to no address.

## Actors

**Debtor**
:   The party who locks collateral and signs cap certificates. Holds an EdDSA key pair (`debtor_pk`, `debtor_sk`) for certificates and a Cardano key for the refund path. Owes the creditor up to the latest cap; can take nothing before expiry.

**Creditor**
:   The anonymous party the channel pays. Holds `user_secret`, the running counter state `(S, r)`, and the stack of cap certificates. Redeems by ZK proof; chooses payout addresses freshly at each redemption.

## Channel state

**Lock** (channel)
:   A UTXO at the tally validator holding the collateral, created once by the debtor. Its datum pins `(user_id, debtor_pk, commit(S, r), expiry)`. The lock is a *state thread*: every redemption consumes it and recreates it with the remainder and an advanced commitment.

**Counter** (`S`)
:   Cumulative amount ever redeemed through this channel. Lives on-chain only as `commit(S, r)`; the opening `(S, r)` is known to the creditor alone. Monotone — no operation decreases it.

**Expiry**
:   A deadline in the lock datum. Before it, only the creditor can spend the lock (redemption). After it, only the debtor can (refund). The creditor's single calendar obligation.

## Certificates

**Cap certificate**
:   A signed statement: "creditor `user_id` may draw up to `cap`, cumulatively, from my channel." Formally `(user_id, cap, signature)` with `signature = EdDSA.sign(debtor_sk, Poseidon(user_id, cap))`. Lives on the creditor's device; never published on-chain. **A ceiling, not a claim**: all certificates for one `user_id` bound the same counter `S`.

**Pump**
:   The act of signing a new certificate with a higher cap. Zero transactions, one signature. This is the micropayment: caps are monotone, so each pump irreversibly extends the creditor's headroom by `new_cap − old_cap`.

**Certificate value**
:   What a rational creditor prices a certificate at: `min(cap, locked − redeemed)`. The covered part is escrowed and seizable; anything above is unsecured credit knowingly extended.

## Operations

**Open**
:   The debtor submits the lock transaction (collateral + datum with `commit(0, r₀)` and the creditor's `user_id`) and signs an initial cap=0 certificate fixing the relationship. The creditor verifies once: lock exists, value, datum names their `user_id`, expiry acceptable.

**Redemption**
:   The creditor spends the lock, proving in zero knowledge: knowledge of `user_secret` behind `user_id`; a valid cap signature; `S_new = S_old + d ≤ cap`; and correct opening/advance of the commitment `commit(S_old, r_old) → commit(S_new, r_new)`. The transaction pays `d` to a fresh address of the creditor's choice and recreates the lock with `value − d` and the new commitment. Terminal when the pot is exhausted — no continuation output required.

**Refund**
:   After expiry, the debtor spends the lock and reclaims the remainder. Validity-range check only; no proof.

## What does not exist

Deliberate absences, each load-bearing:

- **No revocation.** Old certificates are dominated, not dangerous; the creditor keeps the highest and needs nothing else.
- **No revert.** harvest's shop-master rollback power is dropped: in a channel the funder is the adversary, and a revert path would let the debtor undo settlements. Without it, counter monotonicity is airtight.
- **No registration.** The creditor has no account, no address on file, no on-chain footprint until first redemption — and a pseudonymous one after.
- **No watchtower.** The debtor has no unilateral pre-expiry move to watch for.
