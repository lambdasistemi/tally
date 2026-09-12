# Delegation

## Who wants this

A payee running many channels who never wants its signing key online, and never wants to be the reason a customer's service stops. A keeper who would run other people's collections for a fee. A payer who would rather keep their supplier's supplier solvent than watch the chain break two hops down.

## The one change

Subbit's `payer` and `payee` are verification key hashes. Widen them to **credentials** — a key hash or a script hash — and the payee position can be a script. A key is satisfied by a signature. A script is satisfied when its **policy** holds over the whole transaction, checked once. Nothing else in the validator changes; every capability below lives in the payee's own scripts.

| decision | chosen | over | why |
|---|---|---|---|
| where the payee's rules live | a policy script, invoked once per transaction | a new redeemer per rule in the channel validator | the channel validator never learns what a delegation is; the core stays small |
| where the destination lives | the datum of a reference input carrying the payee's NFT | the channel constants; the policy script's code | constants are immutable for a channel's life, and a script hash is too; the payee must be able to re-point without closing every channel |
| how many destinations | one pinned target per incoming channel | a free choice at push time | a pinned target admits no discretion, so a stranger can be allowed to trigger it; a choice is a griefing surface |
| the fee | a bounded carve-out in the policy, or a rebate in the certified figure | a premium on the counter | the counter advance equals the value that left — a theorem — so the channel cannot pay a fee |

## The sweep

```mermaid
flowchart LR
    subgraph receivables["Bob is payee (script s)"]
        A1[(from Alice)]
        A2[(from Dana)]
    end
    subgraph payables["Bob is payer (script s)"]
        B[(to Carol · pinned)]
    end
    A1 -- "draw 40" --> TX{{one transaction<br/>no key signs}}
    A2 -- "draw 25" --> TX
    TX -- "fund 65" --> B
    NFT[policy datum<br/>destinations: Carol's tag<br/>carve-out 0 · min 10] -. reference input .-> TX
```

The policy holds when what Bob's channels release is covered by what lands in his destinations plus the carve-out, and a non-zero draw meets the minimum. A keeper with no position anywhere can submit it. Bob's key stays cold; Bob pays no fee; Bob is not a liveness dependency for Carol. *The payee does not transact* is the theorem, and *pinned destination* and *minimum sweep* are the two guards that make handing the trigger to strangers safe.

## Push-settle

```mermaid
sequenceDiagram
    participant A as Alice · payer
    participant CA as channel A (Alice → Bob)
    participant CB as channel B (Bob → Carol)
    A->>CA: draw 40 with her own certificate
    Note over CA: drawn 0 → 40 · balance 100 → 60
    A->>CB: fund 40
    Note over CB: balance 50 → 90
    Note over A: pays only the fee; her obligation is discharged
```

Alice can perform Bob's collection herself, because the script's consent is code. She has two different moves and they cost different things: **topping up** her own channel buys capacity with new money; **pushing** delivers value she already certified, earlier than Bob would have collected it, and costs her only the fee. A bare fund into Bob's payable — no draw from her channel — is a donation: it validates, and discharges nothing.

## Why one pinned destination

With one pinned target per node, the push graph is a function: from any channel, following pinned edges is a unique path. The route is data, not a decision; any hop can be advanced by anyone; and each new participant who pins extends everyone's reach. That is the network effect, and it is bought with transparency — the graph publishes who supplies whom.

Value advances **one channel per transaction**: a channel has one utxo, so it is funded or drawn in a transaction, never both. A path of three hops takes three transactions, and that is fine, because nothing is ever in flight — every hop moves value already earned at that hop and lands it settled before the next begins. This is why no conditional payments are needed, and also why this is not routing.

Pinning per node is harsh for an operator with several suppliers. Pin **per incoming channel** instead — receivable to payable — and the graph stays a function while one payee serves many.

## The policy datum

```mermaid
flowchart LR
    NFT[(config utxo<br/>Bob's one-shot NFT<br/>datum: destinations, carve-out, minimum)]
    NFT -. reference input, not spent .-> S1[sweep 1]
    NFT -. reference input .-> S2[sweep 2]
    NFT -. reference input .-> S3[sweep n]
    Bob -- "spend and re-output<br/>with a new datum" --> NFT
```

A reference input is read, not consumed, so any number of concurrent sweeps can read the same datum without contention; a spent token would funnel the whole book through one utxo. Bob re-points every channel at once by rewriting the datum. Four places this goes wrong, none modelled in the Lean: the policy must verify the NFT's policy id, name and quantity one, or any datum authorises; the datum must be validated on write, or one bad update stops every sweep; destination changes should be timelocked, or a compromised config key redirects all collections; and every config update invalidates every in-flight sweep that referenced the old utxo — liveness only, since a pusher validates against the exact datum it read.

## Diagnosis from public data

Constants and stages are public, so a payer can walk the pinned graph downstream and read each hop's stage, balance, drain rate and notice period. Three signals are decisive: a hop under notice is already breaking; a hop whose balance is small against its drain rate is starving; a hop whose currency changes is a hard break, since channels are mono-asset. Certified figures are private, so a payer can see whether a hop *will starve*, never whether it is *settled*; and to draw a hop you need that hop's certificate, so a payer can act only on their own edge. That is enough: liquidity propagates one hop per sweep, so the right move on a liquidity failure is to push your own edge, and the right move on anything else is to leave.

## Not in scope

Off-chain routed payments (needs conditional payments — Cardano Lightning's territory), cross-channel netting of claims without moving cash (needs shared state the one-utxo design has nowhere to keep), and funding a payable with a claim rather than cash (would expose the supplier to the customer's customer).
