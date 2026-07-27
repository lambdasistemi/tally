# Cryptography

tally reuses harvest's cryptographic core and deletes roughly half of it. This page is organized as a diff against [harvest's circuit](https://github.com/lambdasistemi/harvest): what carries over unchanged, what simplifies, what disappears.

## Carried over unchanged

**Proof system.** Groth16 on BLS12-381, verified on-chain via Plutus V3's native pairing builtins. One circuit, one trusted setup, one verification key parameterizing the validator.

**Cap certificates.** EdDSA-Poseidon on Jubjub, exactly harvest's format: `(user_id, cap, sig)` with `sig = EdDSA.sign(debtor_sk, Poseidon(user_id, cap))`. The signature is verified **inside the circuit** for the same reason as in harvest: `cap` is a private input, and revealing it to an outside verifier would leak precisely what the design hides — here, the total credit the debtor has extended.

**Identity.** `user_id = Poseidon(user_secret)`, with the circuit proving knowledge of the preimage. In tally this proof carries the whole ownership question (see [Security](../protocol/security.md)): it is the one thing the certificate-signing debtor cannot forge.

**Commitment chain.** `commit(S, r) = Poseidon(S, r)`; the circuit proves the opening of the old commitment and the correct formation of the new one.

**Outer binding.** harvest's Ed25519 pattern, unchanged in structure: the customer key `pk_c` rides through the proof as a pass-through public input, and an Ed25519 signature outside the circuit binds the spend to a specific TxOutRef, amount, and (in tally) payout address, checked by the `VerifyEd25519Signature` builtin.

## Circuit interface

| Public input | tally meaning |
|---|---|
| `d` | Redemption amount |
| `commit_S_old` | Must equal the datum's commitment |
| `commit_S_new` | Becomes the continuation datum's commitment |
| `user_id` | Must equal the datum's pseudonym |
| `debtor_Ax`, `debtor_Ay` | Must equal the datum's `debtor_pk` |
| `pk_c_hi`, `pk_c_lo` | Pass-through; cross-checked against the outer Ed25519 key |

| Constraint | Purpose |
|---|---|
| `user_id == Poseidon(user_secret)` | Ownership |
| `EdDSA.verify(debtor_pk, sig, Poseidon(user_id, cap))` | The ceiling is genuinely the debtor's |
| `S_new == S_old + d` | Counter arithmetic |
| `S_new ≤ cap` | The ceiling binds |
| `commit_S_old == Poseidon(S_old, r_old)` | Chain opens correctly |
| `commit_S_new == Poseidon(S_new, r_new)` | Chain advances correctly |

This is harvest's constraint system verbatim — the circuit was always value-agnostic and knows nothing about tries or coalitions. tally is evidence that the circuit's natural habitat is smaller than the system it was built for.

## Deleted, and why

**The tries and their Merkle proofs.** harvest needs a coalition-wide spend trie because many issuers' certificates bound many users' counters, all against one shared root; every settlement carries a membership (or non-membership) proof served by a data-provider market. In tally the counter commitment sits directly in the channel's own datum — the validator reads `commit_S_old` natively. No trie, no Merkle proofs, no data providers, no MPFS.

**The pending trie and reification.** harvest splits every spend into settlement then redemption because value becomes physical at a shop's till, acknowledged by a casher. tally's redemption pays ADA directly in the settling transaction — the two-phase structure has nothing left to mediate.

**The reificator.** No hardware, no burned-in keys, no funded fee UTXO. The creditor builds their own transaction; whoever they are, they hold the only key that matters.

**The revert power.** Deliberately not carried over — in a two-party channel the funder is the adversary, and a rollback would break counter monotonicity. See [Security](../protocol/security.md).

## Privacy accounting

What an on-chain observer sees per channel: the collateral, the expiry, a pseudonym (`user_id`), a sequence of opaque commitments, and each redemption's `(d, timestamp, payout address)`.

What never appears: any cap (the credit extended), the pump count or granularity, the identity behind `user_id`, any address linkable to it across channels — payout addresses are chosen fresh per redemption, and `user_id` itself never resolves to one.

The scheduled-cap variant ([Taxonomy](../taxonomy.md)) trades some of this away: `cap(t)` in the datum makes the credit schedule public in exchange for making it binding. That trade — legibility for commitment — is exactly the bond-shaped corner of the design space, and it is a variant, not the default.
