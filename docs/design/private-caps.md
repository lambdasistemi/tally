# Private caps

## Who wants this

A payee who does not want the certified figure — the credit it has extended — visible to anyone who watches a draw land. In the base protocol a draw presents the spend certificate openly, so unredeemed headroom becomes public per channel. This variant hides it behind a Groth16 proof. It is a **variant**, not the base: the base protocol is the plain-signature machine the rest of this site describes.

## The shape

```mermaid
sequenceDiagram
    participant B as Bob · payee
    participant L1 as channel
    B->>B: prove in zero knowledge: a valid certificate exists,<br/>drawn + n ≤ spent, commitment opens and advances
    B->>L1: draw n with the proof, not the certificate
    Note over L1: verifier checks the proof against the datum's commitment;<br/>spent never appears on chain
    L1-->>B: n
```

What carries over from the [harvest](https://github.com/lambdasistemi/harvest) circuit unchanged: Groth16 on BLS12-381 verified with Plutus V3's pairing builtins; EdDSA-Poseidon certificates on Jubjub, verified **inside** the circuit because the certified figure is a private input; a Poseidon commitment chain `commit(drawn, r)` advanced per draw; and an outer Ed25519 binding of the proof to the transaction.

| public input | meaning |
|---|---|
| `n` | the draw |
| `commit_old`, `commit_new` | the datum's commitment before and after |
| `tag`, `certKey` | must equal the datum's |
| the outer key | pass-through, cross-checked against the transaction's Ed25519 binding |

| constraint | purpose |
|---|---|
| the certificate verifies against `certKey` over `(tag, spent)` | the ceiling is genuinely the payer's |
| `drawn_new = drawn_old + n` and `drawn_new ≤ spent` | the counter arithmetic and the ceiling, in the circuit |
| `commit_old` and `commit_new` open correctly | the chain advances without revealing `drawn` |

## What it costs

A trusted setup, a circuit toolchain, phone-side proving, about a quarter of a transaction's CPU budget for the verifier, and a commitment in the datum instead of a plain counter. Cumulative draws are still publicly computable from the sum of outflows, so the commitment hides the certified figure and nothing else.

## Decision

| chosen | over | why |
|---|---|---|
| plain signatures as the base | the circuit as the base | the payer's key already gives the ownership property the circuit gave; the only loss is cap secrecy at draw time, mitigated by keeping intermediate certificates and drawing with the smallest sufficient one |
| the circuit as an opt-in variant | dropping it | some payees will price their extended credit as commercially sensitive |

The variant has no Lean model yet. Its counter arithmetic is the base machine's; what it would add is a different evidence record — a proof rather than a certificate — and that is a separate slice.
