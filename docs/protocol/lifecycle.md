# Lifecycle

## Who wants this

A payer who wants to know how many transactions a relationship costs (two, plus one per draw the payee makes); a payee who wants to know how often to look at the chain (once per notice period). Every arrow below is a step of `stepFn`; the stories page plays each one.

## The state machine

```mermaid
stateDiagram-v2
    [*] --> active: open — payer funds
    active --> active: fund (payer) · draw (payee)
    active --> underNotice: notice (payer)
    underNotice --> settled: settle (payee)
    underNotice --> [*]: reclaim (payer, after noticeEnds)
    settled --> [*]: withdraw (payer)
    active --> [*]: mutual (both)
    underNotice --> [*]: mutual (both)
```

Opening is not a step of the validator: the payer creates the utxo with the constants, and the payee verifies it once — value, tag, credentials, notice period — before serving. Everything after that is a step.

## Paying: certify off-chain, draw on-chain

```mermaid
sequenceDiagram
    participant A as Alice · payer
    participant L1 as channel
    participant B as Bob · payee
    A->>L1: open — fund 100, tag, certKey, payer, payee, noticePeriod
    B->>L1: verify once
    loop per request
        A-->>B: spend certificate (tag, spent)
    end
    B->>L1: draw 40 with the highest certificate
    Note over L1: drawn 40 · balance 60
    B->>L1: draw 30 later
    Note over L1: drawn 70 · balance 30
```

Certificates cost nothing and supersede each other; the payee keeps the highest. A draw records exactly what left — the counter advances by the drawn amount and the balance drops by the same — and cannot pass the certified figure.

## Leaving: notice, then settle or reclaim

```mermaid
sequenceDiagram
    participant A as Alice · payer
    participant L1 as channel
    participant B as Bob · payee
    A->>L1: notice, ending at t ≥ upper + noticePeriod
    Note over L1: underNotice
    alt the payee settles in time
        B->>L1: settle — the final draw
        Note over L1: settled
        A->>L1: withdraw the remainder
    else the payee is silent past t
        A->>L1: reclaim everything, once lower ≥ t
    end
```

The notice period is the payee's whole vigilance budget: a payee who looks at the chain at least once per period never loses a claim. A payee who ignores a notice forfeits the uncollected part.

## Topping up

A `fund` adds to the balance and touches nothing else. There is no expiry to extend and no cap to lift: the channel is perpetual until the payer gives notice.

## Mutual

Both credentials satisfied, the channel becomes whatever the transaction says, with no further check — re-pointed, split, ended at once. Every guard above constrains unilateral moves only.

## What this replaces

The earlier tally design closed a channel at a fixed `expiry` set at open, so the creditor carried a calendar obligation and the debtor could never extend. The notice-based lifecycle verified against subbit's validator on 2026-09-12 replaces it: the payer leaves by notice, the payee needs only periodic attention, and funding is perpetual. See the [decisions register](../design/decisions.md).
