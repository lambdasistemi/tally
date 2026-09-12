# Stories

What the channel does, told as what someone wanted and what they saw. Every story ends where its meaning lands; the refusals are forks played from the middle, named for what they teach. The same stories are the simulator's scenarios, so each one can be played.

The cast: **Alice** pays, **Bob** is paid, **Carol** supplies Bob, **Kay** is a keeper who holds nothing, **Mallory** holds nothing and wants Alice's balance. Amounts are abstract units; the notice period is 10.

```mermaid
flowchart LR
    Alice -- "channel A" --> Bob
    Bob -- "channel B" --> Carol
    Kay -. "submits sweeps" .-> Bob
    Mallory -. "tries" .-> Alice
```

## A channel pays as it goes

Alice funds a channel to Bob with 100 and certifies spend three times off-chain: 20, then 50, then 70. Bob draws 40 when he feels like it, then 30. Balance 30, drawn 70, and Alice sent no transaction after the first.

- **The chain checks** that the certificate names this channel's key and tag, that the draw stays under the certified figure, and that the counter advances by exactly what left (*no premium*, *the certificate is the ceiling*, *constants preserved*).
- **Refused**: Bob presenting the 50 certificate after drawing 70 is `beyondCertified` — a certificate below the counter admits no draw at all — and re-presenting the 70 certificate draws nothing (*a stale certificate moves nothing*); a draw of 31 against the 70 certificate is `beyondCertified`; a certificate signed by the wrong key, or presented against a channel with another tag, is `certMismatch`; Bob without his key is `notAuthorised`.
- **Shows**: the counter is a meter reading. Only the highest certificate matters, and losing an older one forfeits nothing.

## Notice, settle, withdraw

Alice is done. She gives notice at the transaction's upper bound 100, naming 110 as the end of notice. Bob makes his final draw — 20 of the 90 certified — and the channel is settled. Alice withdraws the 10 that remain.

```mermaid
sequenceDiagram
    participant A as Alice
    participant L1 as channel
    participant B as Bob
    A->>L1: notice (ends 110)
    Note over L1: underNotice · drawn 70
    B->>L1: settle 20 with the 90 certificate
    Note over L1: settled · balance 10
    A->>L1: withdraw
    Note over L1: off the ledger
```

- **The chain checks** that notice ends no sooner than the notice period past the upper bound, that settle is bounded by the certified remainder, and that withdraw needs a settled channel.
- **Refused**: notice ending at 105 is `noticeTooShort`; a draw under notice is `wrongStage`; withdraw before settle is `wrongStage`; reclaim at 105 is `noticeNotElapsed`.
- **Shows**: the payee's only vigilance is to look at the chain once per notice period.

## An abandoned notice

Alice gives notice and Bob never settles. When the notice has ended, Alice reclaims all 30.

- **The chain checks** that reclaim comes from a channel under notice whose notice ended before the transaction's lower bound, and that it is the payer reclaiming.
- **Refused**: one slot early is `noticeNotElapsed`; Bob reclaiming is `notAuthorised`.
- **Shows**: silence forfeits. A payee who ignores a notice keeps nothing uncollected.

## Topping up

Alice adds 50 mid-life: balance 110, drawn still 40, stage still active.

- **The chain checks** that a fund keeps the stage, strictly increases the balance, and is the payer's move.
- **Refused**: a fund of 0 is `zeroAmount`; Bob funding is `notAuthorised`; a draw the certificate admits but the balance cannot cover is `insufficientBalance`.
- **Shows**: a channel is perpetual. Exhausting it never ends it — the fixed expiry of the earlier design is gone.

## The key-signed sweep

Bob is paid by two customers and pays Carol. In one transaction he draws 40 and 25 from the two receivable channels and funds 65 into his payable to Carol, with one signature. His wallet never holds the money. This works on the validator as it stands today.

```mermaid
flowchart LR
    A1[(from Alice<br/>draw 40)] --> TX{{one transaction<br/>Bob signs once}}
    A2[(from a second payer<br/>draw 25)] --> TX
    TX --> B[(to Carol<br/>fund 65)]
```

- **The chain checks** every step under one view, that Bob's key is among the signers, and that no channel is stepped twice.
- **Refused**: the same channel listed twice is `duplicateChannel`; without Bob's key the draws are `notAuthorised`.
- **Shows**: concentration — many collection positions into one funding position — is a batch, not a feature.

## The payee does not transact

Bob's payee position is a script whose policy pins Carol's channel — by its full identity, not just its tag — as the only destination, with a minimum sweep of 10. Kay, who holds no position anywhere, submits the sweep: 40 drawn from Alice's channel, 40 funded into Carol's. No key signs.

- **The chain checks** that the script is satisfied by its policy over the whole transaction — what its channels release, and the balance that actually leaves them, lands in its destination, and a non-zero draw meets the minimum.
- **Refused**: a fund landing anywhere but Carol's channel is `notAuthorised`; a draw of 5 is `notAuthorised`; Mallory drawing Alice's channel into her own is `notAuthorised`; Mallory sweeping into an impostor channel that carries Carol's tag but her own certificate key is `notAuthorised`, because the destination is the channel's full identity.
- **Shows**: the Lean allows anyone to fund Bob's payable directly, because a transaction that draws nothing satisfies the policy trivially. That is a donation — it discharges nothing — and it is recorded as permitted, not as a defect.

## The payer pushes

Alice wants Bob's supply chain alive. She builds the same sweep herself: 40 drawn from her channel straight into Carol's. Her counter goes 0 → 40, her balance 100 → 60, Carol's channel 50 → 90. Alice's wallet pays only the fee.

- **The chain checks** the same policy as above, and that Alice's counter advances by exactly what moved.
- **Refused**: a push above the certified figure is `beyondCertified`.
- **Shows**: topping up buys capacity; pushing discharges an obligation already certified. They are different moves and cost different things.

## A fee carve-out

Bob's policy lets 2 units leave unaccounted so a keeper is paid. Kay draws 40 and funds 38 into Carol's channel; 2 are hers.

- **The chain checks** that what the script's channels release is covered by what lands in its destination plus the carve-out.
- **Refused**: the same transaction under carve-out 0 is `notAuthorised`; funding 37 under carve-out 2 is `notAuthorised`.
- **Shows**: the counter never pays a fee — that is a theorem — the policy does.

## Mutual consent

Alice and Bob both consent. They re-point the channel to a new payee and halve the balance in one step, or end it on the spot. On the channel where Bob is a script, Alice's key and Bob's cold key — the consent key his policy names — end it instantly, no notice period: 40 to Bob, 60 to Alice.

- **The chain checks** the consent of both participants and nothing else: a key by signing, a script by its consent key (*a script consents only by its consent key*). A collection policy holding is not consent, so Bob-as-a-script cannot be mutual-ed out of a channel by Alice alone.
- **Refused**: either alone is `notAuthorised`; Alice against Bob's script position without the consent key is `notAuthorised` even though a transaction that draws nothing satisfies the policy; a mutual inside a batch with another channel is `mutualNotSolo`.
- **Shows**: nothing is impossible bilaterally, and a script payee can still agree — with its cold key, never through its collection policy.

## One hop per transaction

Alice → Bob → Carol, every position a script with a pinned destination. Kay pushes Alice's 40 into Bob's payable; a second transaction pushes Bob's 40 into Carol's.

- **The chain checks** that a channel funded in a transaction is not drawn in the same one.
- **Refused**: both hops at once is `duplicateChannel`.
- **Shows**: nothing is ever in flight. Each hop lands settled before the next begins, which is why no conditional payments are needed.
