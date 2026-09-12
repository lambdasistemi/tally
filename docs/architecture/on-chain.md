# On-chain

## Who wants this

An implementer who wants to know what the validator must check per step and how many channels one transaction may touch; an auditor comparing this description with subbit's Aiken. There is no on-chain code in this repository — this page describes what the Lean models and what subbit's validator does.

## One validator, one utxo per channel

```mermaid
flowchart TB
    subgraph tx["one transaction"]
        direction LR
        I1[(channel A · draw)] --> V{validator}
        I2[(channel A2 · draw)] --> V
        I3[(channel B · fund)] --> V
        V --> O1[(A' · drawn + n)]
        V --> O2[(A2' · drawn + m)]
        V --> O3[(B' · balance + n + m)]
    end
    K[keys that signed] --> V
    P[policy datum · reference input] -.-> V
```

Every channel is a utxo at the validator with an inline datum `(ownHash, constants, stage)` and the balance as its value. A continuing step consumes it and recreates it at the same address with the same constants; a terminal step consumes it and recreates nothing. The utxo lifecycle is the nonce: a used input no longer exists.

## Batching

A transaction may step many channels. In subbit's validator the lexicographically first channel input carries the redeemer that verifies **every** channel input in order, and the others carry a redeemer that merely asserts they are not the first. So verification runs once for the batch, not once per channel. The Lean's `txFn` models the batch as a list of steps under one shared view and refuses a list that names a tag twice.

## The datum

| field | fixed at | meaning |
|---|---|---|
| `tag` | open | binds certificates to this channel |
| `certKey` | open | the key certificates verify against |
| `payer`, `payee` | open | credentials: a key hash, or a script hash |
| `noticePeriod` | open | least notice the payer may give |
| stage | per step | `active drawn` · `underNotice drawn noticeEnds` · `settled` |

Constants are checked preserved on every continuing output. The balance needs no field; the utxo carries it.

## Per-step checks

| step | validator checks | required credential |
|---|---|---|
| fund | stage active and unchanged; value strictly up | payer |
| draw | stage active; certificate verifies over `(tag, spent)`; `drawn + n ≤ spent`; value down by exactly `n`; continuing output has only the channel's asset | payee |
| notice | stage active → underNotice with the same counter; value not down; `noticeEnds ≥ upper + noticePeriod` | payer |
| settle | stage underNotice → settled; certificate verifies; `n ≤ spent − drawn` | payee |
| withdraw | stage settled | payer |
| reclaim | stage underNotice; `noticeEnds ≤ lower` | payer |
| mutual | both credentials; nothing else; exactly one channel input in the transaction | both |

## Credentials

Today subbit holds `payer` and `payee` as verification key hashes checked in the transaction's required signers. The one change this design proposes is to hold them as credentials, so a script hash may sit in either. A key credential is checked as before. A script credential is checked by requiring the script to run once for the whole transaction — the withdraw-zero pattern — with the policy read from a reference input that carries the payee's NFT. The validator never learns what a policy is; the policy script does.

## The ada floor

On an ada channel the continuing output must hold ada only and still meet min-utxo, so a draw can never empty an ada channel while active — the last few ada stay until withdraw or reclaim. On a native-asset channel the asset can be drawn to zero and the min-ada rides alongside untouched. The Lean does not model the floor.
