# Lifecycle

A complete walkthrough from channel open to refund. Two on-chain transactions bound the whole relationship (open, final close/refund); everything between is one signature per pump and one transaction per partial redemption — however many micro-payments each of those represents.

## Phase 1: Open

The creditor communicates `user_id` (a pseudonym — nothing else). The debtor locks collateral and fixes the channel to that pseudonym.

```mermaid
sequenceDiagram
    participant C as Creditor
    participant D as Debtor
    participant L1 as On-Chain
    C->>D: user_id
    D->>L1: lock tx: [script UTXO: 100 ADA,<br/>datum {user_id, debtor_pk, commit(0,r₀), expiry}]
    D->>C: cap certificate (cap = 0)
    C->>L1: verify once: value, datum user_id, expiry
    Note over C: channel open — no further chain reads needed
```

The cap=0 certificate is worthless by itself; it establishes the certificate chain. The creditor's single verification here is the last time they must read the chain: after it, the pot can only shrink by their own redemptions.

## Phase 2: Pumping

Each payment is a new certificate with a higher cap. No transactions, no fees, no latency.

```mermaid
sequenceDiagram
    participant D as Debtor
    participant C as Creditor
    D->>C: cert (cap = 0.1)
    Note over C: +0.1 headroom
    D->>C: cert (cap = 0.3)
    Note over C: +0.2 headroom
    D->>C: cert (cap = 0.7)
    Note over C: +0.4 headroom<br/>keeps only the highest
```

The creditor discards dominated certificates freely — losing one forfeits nothing while a higher cap is held. Caps may exceed the lock; the creditor prices each certificate at `min(cap, locked − redeemed)` and treats the excess as unsecured credit.

## Phase 3: Partial redemption

The creditor decides amount and timing unilaterally. Say the highest cap is 0.7 and they draw 0.4:

```mermaid
sequenceDiagram
    participant C as Creditor
    participant L1 as On-Chain
    C->>C: ZK proof: knows user_secret,<br/>cap sig valid, 0 + 0.4 ≤ 0.7,<br/>commit(0,r₀) → commit(0.4,r₁)
    C->>L1: redemption tx consumes lock
    Note over L1: validator checks:<br/>1. proof valid against datum commit<br/>2. payout d = 0.4 to creditor's fresh address<br/>3. continuation: [script UTXO: 99.6,<br/>datum {…, commit(0.4,r₁), expiry}]<br/>4. before expiry
    L1->>C: 0.4 ADA to fresh address
```

The channel remains open: the debtor keeps pumping against the same lock, the creditor redeems again later. Every redemption consumes the state UTXO, so the TxOutRef changes each round — a used proof is dead because the input it names no longer exists. The ledger itself serializes the commitment chain; the counter cannot fork.

## Phase 4: Continued relationship

```mermaid
graph LR
    O[open: lock 100] --> P1[pump ×20<br/>cap 0 → 0.7]
    P1 --> R1[redeem 0.4]
    R1 --> P2[pump ×50<br/>cap 0.7 → 2.1]
    P2 --> R2[redeem 1.5]
    R2 --> P3[pump …]
```

Seventy micropayments, two on-chain transactions so far. Observers see the redemption amounts and the pseudonym — never the caps, never the pump granularity, never an address linkable across channels.

## Phase 5: Close

Two terminal paths, mutually exclusive by time:

**Exhaustion (creditor).** A redemption that empties the pot needs no continuation output; the channel ends.

**Refund (debtor).** After expiry, the debtor spends the lock and reclaims the remainder — validity-range check, no proof. The creditor's one obligation across the whole lifecycle is to redeem what they are owed before this deadline.

```mermaid
stateDiagram-v2
    [*] --> open: lock tx
    open --> open: pump (off-chain) / partial redemption
    open --> closed: exhausting redemption
    open --> refunded: refund tx (after expiry)
    closed --> [*]
    refunded --> [*]
```
