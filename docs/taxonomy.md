# Vocabulary

One word per thing, shared with the Lean. A reader who wants to know whether a page and the model agree can grep for the same identifier in both.

## Who wants this

A payer who pays per request and does not want to hold a lawyer's vocabulary in their head; a payee who runs thousands of these and needs the words in their dashboard to be the words in the proof; a reviewer who needs to know that "notice" on the security page is `notice` in `stepFn`.

## The words

| word | Lean | meaning | subbit's word |
|---|---|---|---|
| **payer** | `Constants.payer` | funds the channel; gives notice; withdraws or reclaims | consumer |
| **payee** | `Constants.payee` | draws against the balance; settles | provider |
| **balance** | `Channel.balance` | value locked at the script | value |
| **drawn** | `Stage.active drawn` | cumulative amount the payee has taken | subbed |
| **spend certificate** | `SpendCert`, field `spent` | the payer's signature over `(tag, spent)`: the cumulative figure the payee may draw up to | iou, owed |
| **tag** | `Constants.tag` | binds certificates to one channel | tag |
| **fund** | `Step.fund` | payer adds to the balance | add |
| **draw** | `Step.draw` | payee takes up to the certified figure | sub |
| **notice** | `Step.notice`, `Stage.underNotice`, `noticePeriod`, `noticeEnds` | the payer's exit: a period during which the payee settles, after which the payer reclaims | close, Closed, close_period, elapse_at |
| **settle** | `Step.settle`, `Stage.settled` | the payee's final draw under notice | settle |
| **withdraw** | `Step.withdraw` | payer takes the remainder after settlement | end |
| **reclaim** | `Step.reclaim` | payer takes everything after a notice the payee ignored | elapse |
| **mutual** | `Step.mutual` | both consent; anything follows | Mutual |
| **credential** | `Credential.key`, `Credential.script` | who may authorise: a key by signature, a script by its policy | (key hash only) |
| **policy** | `Policy`: `destination`, `carveOut`, `minSweep`, `consentKey` | what satisfies a script payee over a whole transaction: one destination channel named by its full constants, a fee carve-out, a minimum sweep; and the cold key whose signature is the script's consent to a mutual | — |
| **consents** | `consents` | a credential that agrees to a mutual: a key by its own signature, a script by its consent key; a collection policy holding is never consent | — |
| **sweep** | a transaction of draws and funds | the payee's periodic collection into its own payables | — |

## What it is

```mermaid
flowchart TB
    subgraph tranche["what a certificate is worth"]
        direction LR
        S[certified figure `spent`] --> C{covered by<br/>the balance?}
        C -- "up to the balance" --> SC[a spend certificate:<br/>prefunded, seizable, no credit risk]
        C -- "above the balance" --> IOU[an IOU:<br/>unsecured, default possible]
    end
```

A **pre-funded settlement account**: participants place funds in advance and obligations settle against that balance. The payee draws down; the payer gives notice; the remainder returns. Nobody holds the money on anyone's behalf, so it is not escrow; nothing can be forfeited as a penalty, so it is not collateral in the bond sense.

The certificate is the load-bearing word. It is **not** an IOU — an IOU acknowledges unsecured debt, and the whole point here is that no one has funds at risk. It is the payer's declaration about their own already-committed money: *this much has been spent*. The counter on chain records *this much has been drawn*, and the validator enforces `drawn ≤ spent`. Two numbers, one inequality, and the uncollected difference is the payee's earnings.

The one place the word IOU is right is the tranche **above** the balance: a payer may certify more than is locked, and the payee who serves against that excess is extending unsecured credit. That tranche is what makes this study different from a plain channel, and it deserves its own word rather than borrowing the certificate's.

## What it is not

**Not a classic payment channel.** A Spilman-style close re-divides money already fully locked and is terminal. Here partial draws keep the relationship open, and the certified figure may exceed the balance.

**Not a bond.** A bond commits to future payments at issuance and is negotiable. A certificate is voluntary, issued as the payer chooses, and non-negotiable by construction — it is a reading of one channel, bound by key and tag, that cannot be split, summed or presented elsewhere.

**Not a routed network.** Value advances one channel per transaction and is never in flight, so there are no conditional payments and nothing to route. Multi-hop settlement is a pipeline of sweeps, each safe on its own.

## Financial register, for prose

When a page needs a sentence rather than an identifier: the payee **draws down** against a **pre-funded** balance; the payer's exit is a **notice period**; a payee's collection is a **sweep**; many receivables into one payable is a **concentration**; the payer discharging an obligation by funding the payee's own supplier is a **payment on behalf**.
