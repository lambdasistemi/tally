# Security

## Who wants this

A payer who wants to know the payee cannot take more than was certified; a payee who wants to know the payer cannot claw back what was earned; both wanting to know what a stranger with a copy of a certificate can do. The answers are theorems in `lean/Tally/ChannelGoals.lean`, named below.

## Who can do what, alone

```mermaid
flowchart LR
    subgraph payer["payer, unilaterally"]
        F[fund] --> N[notice] --> R[reclaim after notice ends]
        N --> W[withdraw after settle]
    end
    subgraph payee["payee, unilaterally"]
        D[draw up to spent] --> S[settle up to spent]
    end
    subgraph both["both together"]
        M[mutual: anything]
    end
```

| party | can | cannot | theorem |
|---|---|---|---|
| payee | draw, then settle, up to the certified figure, whenever it likes | draw beyond the figure; draw twice on one certificate; end the channel; touch the constants | *the certificate is the ceiling*, *a stale certificate moves nothing*, *only the payer funds, gives notice, withdraws and reclaims*, *constants preserved* |
| payer | fund at any time; give notice; withdraw after settle; reclaim after a notice the payee ignored | shorten the notice; take anything while the payee still has time to settle; decrease the counter | *notice cannot be shortened*, *reclaim waits*, *withdraw only after settlement*, *the counter never decreases* |
| anyone else | nothing with a key payee; with a script payee, only what the policy pins | redirect proceeds; draw below the minimum; step a channel twice in a transaction; consent to a mutual on a script's behalf without its consent key | *a key payee still needs its key*, *pinned destination*, *what leaves is what is counted*, *minimum sweep*, *one hop per transaction*, *a script consents only by its consent key* |

## Replay, and the tag

A spend certificate is a signature over `(tag, spent)` and nothing else — not the utxo, not the script hash. So it is valid against **any** channel with the same certificate key and tag. Presenting the same certificate twice against one channel is harmless: the counter already reached the figure, and an accepted draw is for zero. Presenting it against a *second* channel that shares the pair would let the payee draw the same spend twice.

```mermaid
sequenceDiagram
    participant M as Mallory
    participant X as channel X (tag x)
    participant Y as channel Y (tag y)
    M->>X: draw with Alice's certificate for tag x — accepted up to spent
    M->>Y: draw with the same certificate
    Y-->>M: refused certMismatch
```

The defence is the payer's: choose a unique tag at open (subbit recommends the hash of an input of the opening transaction). The loss from a reused pair is one-sided — only the payer can be over-drawn — which is why the design tolerates it and subbit even uses a shared tag deliberately across an ada and a stablecoin channel. *A certificate binds one channel* and *a certificate binds one key* are the theorems: a wrong tag or a wrong certificate key is refused before anything else is looked at.

## No premium

The counter advance equals the value that leaves, exactly. There is no way to discharge 40 of obligation while releasing 39, so a fee can never be taken from the channel. A rebate lives off-chain in the certified figure, or in a bounded carve-out the payee's policy permits. *No premium* is the theorem.

## The delegated payee's new surface

Making the payee a script adds exactly one thing: a transaction that draws from the payee's channels can be built by anyone. What it cannot do is decided by the policy, and four guards keep it honest — proceeds must land in the one pinned destination, named by its full constants so an impostor with the same tag collects nothing and no fund is claimed twice; a non-zero draw must meet a minimum so dust sweeps cannot churn the payee's utxos; a channel is stepped at most once per transaction so nothing is in flight; and a script consents to a mutual only through the consent key its policy names, so the payer cannot rewrite a script-payee channel alone. The first audit of this design found the impostor, the double claim and the automatic consent; all three are now theorems or guards. Two costs remain and are not theorems: a wide sweep couples the liveness of the channels it touches (one stale input fails the batch, and anyone can front-run it), and the pinned graph publishes who supplies whom.

## What is not proved

That signatures verify, that the policy datum is read from the right NFT-carried reference input, that config changes are timelocked, that a wide batch is not front-run, that a certified figure above the balance is a liability of anyone — these are outside the model. The [Lean design](../design/lean.md) page lists what the model omits and what has not been audited.
