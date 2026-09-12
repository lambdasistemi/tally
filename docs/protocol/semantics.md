# Semantics

## Who wants this

A reviewer who needs the exact shape of every value the validator sees, in the words the Lean uses, before reading any theorem. Every type below is a declaration in `lean/Tally/Channel.lean`; the names are the same.

## The types

```mermaid
classDiagram
    class Constants {
        tag : Tag
        certKey : Key
        payer : Credential
        payee : Credential
        noticePeriod : Time
    }
    class Channel {
        consts : Constants
        stage : Stage
        balance : Amount
    }
    class Stage {
        active(drawn)
        underNotice(drawn, noticeEnds)
        settled
    }
    class SpendCert {
        key : Key
        tag : Tag
        spent : Amount
    }
    class Credential {
        key(k)
        script(s)
    }
    class Policy {
        destinations : List Tag
        carveOut : Amount
        minSweep : Amount
    }
    Channel --> Constants
    Channel --> Stage
    Constants --> Credential : payer, payee
    SpendCert ..> Constants : binds by key and tag
    Credential ..> Policy : a script is satisfied by its policy
```

**Constants**
:   Fixed for the life of a channel: the `tag` that binds certificates to it, the `certKey` certificates must verify against, the `payer` and `payee` credentials, and the `noticePeriod` — the least notice the payer must give.

**Channel**
:   One utxo at the validator: its constants, its stage, and the `balance` locked there.

**Stage**
:   `active drawn` while the channel pays; `underNotice drawn noticeEnds` after the payer's notice; `settled` after the payee's final draw. `drawn` is the cumulative amount the payee has taken and never decreases.

**Spend certificate**
:   The payer's signature over `(tag, spent)`. In the model it is evidence that already verified: the machine checks only that `key` and `tag` are this channel's. `spent` is cumulative; each certificate supersedes every lower one.

**Credential**
:   Who may authorise a step. A `key` is satisfied by a signature in the transaction. A `script` is satisfied when its policy holds over the whole transaction, checked once.

**Policy**
:   What satisfies a script payee: the `destinations` its proceeds may be funded into, the `carveOut` that may leave unaccounted, and the `minSweep` a non-zero draw must reach.

## The steps

| step | who | from | to | guards |
|---|---|---|---|---|
| `fund n` | payer | active | active, balance + n | n > 0 |
| `draw n cert` | payee | active d | active (d + n), balance − n | cert binds; d + n ≤ spent; n ≤ balance |
| `notice t` | payer | active d | underNotice d t | upper + noticePeriod ≤ t |
| `settle n cert` | payee | underNotice d | settled, balance − n | cert binds; d + n ≤ spent; n ≤ balance |
| `withdraw` | payer | settled | off the ledger | — |
| `reclaim` | payer | underNotice _ t | off the ledger | t ≤ lower |
| `mutual next` | both | any | `next`, anything | — |

`lower` and `upper` are the transaction's validity bounds. Every refusal has a name — `wrongStage`, `notAuthorised`, `zeroAmount`, `certMismatch`, `beyondCertified`, `insufficientBalance`, `noticeTooShort`, `noticeNotElapsed`, `duplicateChannel` — and the simulator reports it.

## Transactions

A transaction steps many channels at once, each at most once. Every step sees the same **view**: the keys that signed, plus every script mentioned by a stepped channel whose policy holds. For a script `s`, the policy holds when

```
drawnFrom s tx ≤ fundedInto (policy s) tx + carveOut
and (drawnFrom s tx = 0 or minSweep ≤ drawnFrom s tx)
```

where `drawnFrom` sums the draws and settles from channels whose payee is `s`, and `fundedInto` sums the funds into channels whose tag is among the policy's destinations.

## What is not modelled

Signature verification (a certificate is evidence), the currency (one abstract unit per channel; subbit's channels are mono-asset), the min-utxo floor on ada channels, transaction fees, and the Defer/Main batching mechanics. Where withdrawn and reclaimed value goes is fixed by the validator, not the model: to the payer.
