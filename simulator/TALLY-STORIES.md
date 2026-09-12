# Tally stories

The stories the simulator plays and the docs open with. Each is a tree: a
trunk that ends where its meaning lands, and forks that teach a refusal or a
permitted surprise. The labelled bullets are what the scenario gate extracts
into atomic claims; the labels are `Who`, `The chain checks`, `Money`,
`Fails closed` and `Shows`.

Cast, from outside the Lean: **Alice** (a payer), **Bob** (a payee; later a
script), **Carol** (Bob's supplier, so Bob's payee), **Kay** (a keeper with no
position in any channel), **Mallory** (holds nothing, wants Alice's balance).
Amounts are abstract units; the notice period is 10; every transaction's
validity window is `[lower, upper]`.

## 1. A channel pays as it goes

Alice funds a channel to Bob and certifies spend three times off-chain; Bob
draws twice, whenever he likes.

- **Who**: Alice locks 100 as `payer`; Bob is `payee`; both are keys.
- **The chain checks**: a draw presents a spend certificate whose key and tag
  bind this channel, and is accepted only up to the certified figure
  (`draw_bounded_by_cert`); the counter advances by exactly the value that
  leaves (`draw_no_premium`); constants never change (`constants_preserved`).
- **Money**: certificates for 20, 50, 70 cost no transaction; Bob draws 40
  (balance 60, drawn 40), then 30 (balance 30, drawn 70).
- **Fails closed**: Bob presenting the 50 certificate after drawing 70 is
  refused `beyondCertified` — a certificate below the counter admits no draw at
  all; re-presenting the 70 certificate draws nothing
  (`stale_cert_moves_nothing`); a draw of 31 against the 70 certificate is
  refused `beyondCertified`; a certificate signed by the wrong key is refused
  `certMismatch` (`cert_wrong_key_refused`); Mallory presenting Alice's
  certificate against a channel with another tag is refused `certMismatch`
  (`cert_wrong_tag_refused`); Bob drawing without his key is refused
  `notAuthorised` (`draw_requires_payee`).
- **Shows**: the counter is a meter reading; only the highest certificate
  matters.

Forks: stale certificate (refused, then the highest re-presented for nothing);
beyond certified; wrong tag; wrong key; unsigned draw.

## 2. Notice, settle, withdraw

Alice is done; she gives notice. Bob makes his final draw during the notice
period; Alice takes what is left.

- **Who**: the channel of story 1 at balance 30, drawn 70, certified 90.
- **The chain checks**: notice ends no sooner than the notice period past
  the transaction's upper bound (`notice_respects_period`); settle is bounded
  by the certified remainder and leaves the channel settled
  (`settle_bounded`); withdraw is accepted only from a settled channel
  (`withdraw_only_after_settle`).
- **Money**: Alice gives notice at upper 100 with notice ending 110; Bob
  settles 20 (balance 10); Alice withdraws the 10.
- **Fails closed**: notice ending at 105 is refused `noticeTooShort`; a draw
  under notice is refused `wrongStage`; Alice withdrawing before Bob settles
  is refused `wrongStage`; Alice reclaiming at lower 105 is refused
  `noticeNotElapsed` (`reclaim_not_early`).
- **Shows**: the payee's only vigilance is to look once per notice period.

Forks: notice too short; draw under notice; withdraw before settle; reclaim
too early.

## 3. An abandoned notice

Alice gives notice and Bob never settles. When the notice has ended, Alice
reclaims everything.

- **Who**: the channel of story 1 at balance 30, drawn 70.
- **The chain checks**: reclaim is accepted only from a channel under notice
  whose notice ended before the transaction's lower bound
  (`reclaim_not_early`); it requires the payer (`payer_steps_require_payer`).
- **Money**: notice at upper 100 ending 110; at lower 110 Alice reclaims 30.
- **Fails closed**: reclaim at lower 109 is refused `noticeNotElapsed`; Bob
  reclaiming is refused `notAuthorised`.
- **Shows**: silence forfeits; the payee who ignores a notice keeps nothing
  uncollected.

Forks: one slot early; the payee tries to reclaim.

## 4. Topping up

Alice adds funds mid-life; nothing else moves.

- **Who**: the channel of story 1 at balance 60, drawn 40.
- **The chain checks**: a fund keeps the stage and strictly increases the
  balance (`fund_only_funds`); it requires the payer
  (`payer_steps_require_payer`); the counter never decreases
  (`drawn_monotone`).
- **Money**: Alice funds 50: balance 110, drawn 40.
- **Fails closed**: a fund of 0 is refused `zeroAmount`; Bob funding is
  refused `notAuthorised`; a draw the certificate admits but the balance
  cannot cover (certified 150, draw 70 at balance 60) is refused
  `insufficientBalance`.
- **Shows**: a channel is perpetual; exhausting it never ends it.

Forks: zero fund; the payee funds; beyond the balance.

## 5. The key-signed sweep

Bob collects from two payers and pre-funds his supplier in one transaction,
signed once. This works on today's validator.

- **Who**: two channels where Bob is `payee` (from Alice, and from a second
  payer), one channel where Bob is `payer` and Carol is `payee`; Bob is a
  key on all three.
- **The chain checks**: every step of a batch is checked under one view; the
  sweep is accepted with Bob's key (`sweep_with_key`); no channel is stepped
  twice (`no_serial_hop`).
- **Money**: draw 40 and 25 from the two receivables, fund 65 into the
  payable; Bob's wallet never holds it.
- **Fails closed**: the same channel listed twice is refused
  `duplicateChannel`; without Bob's key the draw is refused `notAuthorised`
  (`key_payee_needs_key`).
- **Shows**: concentration — many collection positions into one funding
  position — is a batch, not a feature.

Forks: duplicate channel; no key.

## 6. The payee does not transact

Bob's payee position is a script whose policy pins Carol's channel as the
destination. Kay, a keeper with no position anywhere, submits the sweep.

- **Who**: Alice's channel has `payee = script s`; Bob's channel to Carol
  has `payer = script s`; the policy for `s` names that channel — its full
  constants, not just its tag — as the one destination, carve-out 0, minimum
  sweep 10. Kay holds no key that matters.
- **The chain checks**: a script is satisfied by its policy over the whole
  transaction, not by a key (`sweep_needs_no_key`); what the script's
  channels release lands in its destination (`pinned_destination`), and so
  does the balance that actually left them (`script_release_bounded`); a
  non-zero draw meets the minimum (`min_sweep_enforced`).
- **Money**: Kay draws 40 from Alice's channel into Carol's; no key signs.
- **Fails closed**: a sweep whose fund lands in a channel not pinned is
  refused `notAuthorised`; a draw of 5 is refused `notAuthorised` (below the
  minimum); Mallory drawing Alice's channel into her own channel is refused
  `notAuthorised`; Mallory opening an impostor channel with Carol's tag but
  her own certificate key and payee, and sweeping into it, is refused
  `notAuthorised` — the destination is the channel's full identity.
- **Shows**: the Lean allows anyone to fund Bob's payable directly
  (`drawnFrom` is zero, so the policy holds) — a donation, which discharges
  nothing; recorded as permitted, not as a defect.

Forks: destination not pinned; below minimum; Mallory's channel; the
impostor destination; a bare donation.

## 7. The payer pushes

Alice wants Bob's supply chain alive. She submits the sweep herself, pays the
fee, and discharges what she already certified.

- **Who**: as story 6, but Alice builds and submits.
- **The chain checks**: the same acceptance as story 6 (`sweep_needs_no_key`);
  the draw advances Alice's counter by exactly what moved
  (`draw_no_premium`).
- **Money**: draw 40 from Alice's channel into Carol's: Alice's drawn 0 → 40,
  balance 100 → 60, Carol's channel 50 → 90; Alice's wallet pays only the
  fee.
- **Fails closed**: a push above the certified figure is refused
  `beyondCertified`.
- **Shows**: topping up buys capacity; pushing discharges an obligation.

Forks: beyond certified.

## 8. A fee carve-out

The policy lets 2 units leave unaccounted so a keeper is paid.

- **Who**: as story 6 with carve-out 2.
- **The chain checks**: coverage is bounded by destinations plus the
  carve-out (`pinned_destination`).
- **Money**: draw 40, fund 38 into Carol's channel; 2 leave the accounting.
- **Fails closed**: the same transaction under carve-out 0 is refused
  `notAuthorised`; fund 37 under carve-out 2 is refused `notAuthorised`.
- **Shows**: the counter never pays a fee; the policy does.

Forks: carve-out 0; one unit short.

## 9. Mutual consent

Both consent; the channel can become anything, at once. A key consents by
signing; a script consents through the consent key its policy names — Bob's
cold key, the one that may rewrite the policy.

- **Who**: Alice (key) and Bob on the channel of story 1; then Alice and
  Bob-as-a-script (story 6's channel), whose policy names Bob's cold key as
  its consent key.
- **The chain checks**: a mutual step requires the consent of both
  participants (`mutual_requires_both`) and checks nothing else; a script
  consents only when its consent key signed (`mutual_needs_consent`) — a
  policy holding is never consent.
- **Money**: Alice and Bob re-point the key channel to a new payee and halve
  the balance in one step. On the script channel, Alice's key and Bob's cold
  key end it instantly, no notice period, 40 to Bob and 60 to Alice.
- **Fails closed**: Alice alone is refused `notAuthorised`; Bob alone is
  refused `notAuthorised`; Alice against Bob's script position without the
  consent key is refused `notAuthorised` even though a transaction that draws
  nothing satisfies the policy; a mutual inside a batch with another channel
  is refused `mutualNotSolo`.
- **Shows**: nothing is impossible bilaterally, and a script payee can still
  agree — with its cold key, never through its collection policy.

Forks: one signature; against a script without the consent key; inside a
batch.

## 10. One hop per transaction

A conveyor advances one channel per transaction, never two in a row.

- **Who**: Alice → Bob → Carol, every position a script with a pinned
  destination.
- **The chain checks**: a channel funded in a transaction is not drawn in it
  (`no_serial_hop`).
- **Money**: Kay pushes Alice's 40 into Bob's payable; a second transaction
  pushes Bob's 40 into Carol's.
- **Fails closed**: both hops in one transaction are refused
  `duplicateChannel`.
- **Shows**: nothing is ever in flight; each hop lands settled before the
  next begins, so no conditional payments are needed.

Forks: both hops at once.
