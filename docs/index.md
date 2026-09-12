# tally

**A pre-funded settlement account between a payer and a payee, on Cardano** — the payer funds it once, certifies spend off-chain for free, and the payee draws against the balance whenever it likes. The design is stated in Lean 4, every guarantee is a proved theorem, and the simulator on this site is built from that Lean alone.

## Who this is for, and the stories

| reader | what you want | start here |
|---|---|---|
| a **payer** paying a service per request | to pay thousands of times and transact twice | [A channel pays as it goes](stories.md#a-channel-pays-as-it-goes) |
| a **payee** running many channels | to collect on your own schedule, or never come online at all | [The payee does not transact](stories.md#the-payee-does-not-transact) |
| an **operator** in the middle of a supply chain | to fund your suppliers from what your customers owe you, in one transaction | [The key-signed sweep](stories.md#the-key-signed-sweep) |
| a **keeper** | to run other people's collections for a fee, holding no key that matters | [A fee carve-out](stories.md#a-fee-carve-out) |
| a **reviewer** of the design | the rulings, the Lean, the theorems, the mutants, what is not audited | [The Lean design](design/lean.md) |

## The instrument in one picture

```mermaid
flowchart LR
    A[Alice · payer] -- "fund (on-chain, rarely)" --> C[(channel<br/>balance · drawn)]
    A -. "spend certificate<br/>(off-chain, per request)" .-> B[Bob · payee]
    B -- "draw up to the certified figure" --> C
    C -- "notice · settle · withdraw / reclaim" --> A
```

The channel keeps two numbers: the **balance** locked at the script and the cumulative **drawn**. The payer's signed cumulative figure — the **spend certificate** — is the ceiling the payee may draw up to. Nothing is owed in the credit sense: the money is already there, and `drawn ≤ spent` is a theorem.

## Reading map

| page | question it answers |
|---|---|
| [Stories](stories.md) | What happens, for whom, and what is refused — ten stories with forks |
| [Vocabulary](taxonomy.md) | What this instrument is, what it is not, and the one word per thing shared with the Lean |
| [Semantics](protocol/semantics.md) | The types: constants, stages, certificates, steps, transactions |
| [Lifecycle](protocol/lifecycle.md) | The state machine and every transaction, as diagrams |
| [Security](protocol/security.md) | What each party can do unilaterally, and the replay that the tag prevents |
| [On-chain](architecture/on-chain.md) | One validator, one utxo per channel, batching |
| [Delegation](design/delegation.md) | The payee as a script: pinned destinations, sweeps, push-settle, keepers |
| [The Lean design](design/lean.md) | The model, the theorem surface, the mutant ledger, what is not audited |
| [Simulator](simulator.md) | Play the machine the Lean defines |
| [Private caps](design/private-caps.md) | The Groth16 variant that hides the certified figure |

## Prior art

Functionally this is [subbit.xyz](https://subbit.xyz/) — the unidirectional channel with a cumulative counter that [kompact-io/subbit-xyz](https://github.com/kompact-io/subbit-xyz) had first and has working Aiken for. The machine on this site was re-derived and then verified against their validator source on 2026-09-12; the one extension is the payee as a credential. Their vocabulary is mapped to this site's in the [Lean module header](design/lean.md#vocabulary).

## Status

A design study, Lean-governed. Twenty-three theorems and eight accepting inversions are proved (`lake build` green, zero `sorry`, standard axioms only). Two independent audits: the first returned eight findings, all repaired; the second, on the repaired model, passed — the [theorem register](design/theorems.md) records both with their limits. The simulator has not been independently audited. There is no on-chain code and none is planned in this slice.
