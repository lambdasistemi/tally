# Decisions register

Machine-facing register of the rulings the design rests on. Each row quotes the
operator verbatim, records the precision added in conversation, and names what
it supersedes. The Lean model's doc comments cite these identifiers; reader
pages refer to decisions by their titles, never by these codes.

All rulings below were made on 2026-09-12 unless dated otherwise. Rows marked
*design-owner proposal* were not ruled on and stand only until the operator
rules; a ruling that lives only in a chat transcript did not happen, which is
why they are written here.

| id | title | operator's words | precision added | status |
|---|---|---|---|---|
| D-001 | Vocabulary is financial, not branded | "subbit is not a fin term" | The channel is a **pre-funded settlement account**; the payee **draws down**; the payer gives **notice**; a payee's periodic collection is a **sweep**; many receivable lines into one payable is a **concentration**. | ruled |
| D-002 | The signed cumulative figure is a spend certificate, not an IOU | "IOU is SOOOO WRONGGG" / "it's a spent certificate, not an IOU" | Noun compound **spend certificate** (`SpendCert`), field `spent`; the on-chain counter is `drawn`; the invariant reads `drawn ≤ spent`. An IOU acknowledges *unsecured* debt; the certified figure is a claim on funds already locked. | ruled |
| D-003 | Certificates are non-negotiable; accounting is per channel | "so subs are possible, what is not possible is to move credits as signatures are over cumulative values" | A certificate is a reading of one channel, bound by `(certKey, tag)`; it cannot be split, summed or presented elsewhere. Replay across two channels sharing the pair is the payer's risk (subbit `tag.md`) and never the payee's. | ruled |
| D-004 | The payee does not transact | "the point was that Bob doesn't need to transact" (after "to give the payee the chance to use his credit channels to fuel his own debit channels") | The payee position becomes a **script credential** satisfied by its policy over the whole transaction, not by a key. A sweep is then accepted with no key signature; any keeper may submit it. | ruled |
| D-005 | The payer may push-settle | "Alice … can choose between topup and spend certificate reduction, by topping up a hardcoded Bob spending channel" | One transaction: draw from the payer's channel, fund the payee's pinned payable. The payer submits and pays only the fee; her debt is discharged. Distinct from a bare fund (a donation), which discharges nothing. | ruled |
| D-006 | One pinned delegation compresses the graph | "the graph compresses only, if there is only one hardcoded delegation" | Out-degree one makes the route data, not a decision: any hop can be advanced by anyone. Pin-per-incoming-edge (receivable → payable) keeps the graph functional while letting one payee serve several suppliers. | ruled; per-edge refinement open |
| D-007 | The delegation target lives in an NFT-carried datum | "I think the delegator should come from an NFT datum so the payee can change it." | Policy read from a **reference input** carrying the payee's one-shot NFT; the payee re-points every channel by rewriting that datum. Recommendations, not rulings: verify policy id, name and quantity one; validate the datum on write; timelock destination changes. | ruled |
| D-008 | No premium on the counter | "can we pay the fee back to alice via a subbed premium?" | Refused by the source: the counter advance equals the value that left, exactly (`draw_no_premium`). A fee rebate lives off-chain in the certified figure, or as a bounded **carve-out** the policy permits to leave unaccounted. | ruled |
| D-009 | One protocol change only | "ok, enough, no subbit changes are necessary?" | `payer` and `payee` widen from a key hash to a **credential**; the auth check becomes credential satisfaction. Every other capability lives in the payee's own scripts. | ruled |
| D-010 | Lean proofs are the endpoint | "stop at the lean proofs, do not proceed with on-chain code" | No Aiken in this slice. | ruled |
| D-011 | The simulator ships inside the docs | "also release with the lean-simulator done right embedded in the docs" | Simulator built from the Lean alone, embedded in the MkDocs site, released. | ruled |
| D-012 | Names are shared between docs and Lean | "improve the docs setting a decent namings to things so they gets reflected in the lean model formalization" | Vocabulary fixed in the Lean module header and used verbatim on every page: payer / payee, `SpendCert` / `spent` / `drawn` / `balance`, `fund` / `draw` / `notice` / `settle` / `withdraw` / `reclaim` / `mutual`, `active` / `underNotice` / `settled`, `noticePeriod` / `noticeEnds`, `destinations` / `carveOut` / `minSweep`. | ruled |
| D-013 | Plain-signature protocol is the base; private caps are a variant | Issue #3, 2026-07-27: "Proposal: plain-signature protocol becomes the base design; Groth16 demoted to an optional 'private caps' variant." | The Groth16 page is kept as the private-caps variant. | operator's own proposal, adopted |
| D-014 | Notice-based lifecycle replaces the fixed expiry | — | tally's earlier design closed a channel at a fixed `expiry` set at open; the subbit lifecycle verified today closes by the payer's **notice** plus a `noticePeriod`, so the payee's only vigilance is to look once per notice period. Issue #4's top-up and expiry extension fold into `fund` and into notice being the payer's move. | design-owner proposal |
| D-015 | Two words for the two tranches | — | Up to the balance: a **spend certificate** (prefunded, no credit risk). Above the balance: genuinely an **IOU** (unsecured; default possible). tally's above-collateral tranche is the one place the word IOU is right. | design-owner proposal |
