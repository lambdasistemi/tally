import Tally.Channel
import Lean.Data.Json

/-!
# Tally — the trace driver

Imported by nothing. Runs `stepFn` and `txFn` over a boundary grid, seeded
traces and every step of every scenario branch, and prints one JSON document
through `ToJson` instances only (never `Repr` parsing). The simulator embeds
the output as its corpus; the trace gate regenerates it and compares.

Result cells follow `Except`: `{"ok": …}` (an `Option Channel`, or a list of
them, `null` for `none`) or `{"error": "<Refusal>"}` — refusal parity is a
gate, not a reading.

Run from `lean/`: `lake build && lake env lean TallyTraceDriver.lean`.
The scenario files are read relative to `lean/`: `../simulator/tally-scenarios`.
-/

open Lean

namespace Tally

deriving instance ToJson for Credential, Constants, Stage, Channel, SpendCert, Step, Refusal, Policy
deriving instance FromJson for Credential, Constants, Stage, Channel, SpendCert, Step, Policy

instance : ToJson StepView :=
  ⟨fun v => Json.mkObj [("signers", toJson v.signers), ("consents", toJson v.consents), ("lower", toJson v.lower), ("upper", toJson v.upper)]⟩
instance : ToJson Tx :=
  ⟨fun t => Json.mkObj [("steps", toJson t.steps), ("keySigners", toJson t.keySigners), ("lower", toJson t.lower), ("upper", toJson t.upper)]⟩

def exceptJson {ε α : Type} [ToJson ε] [ToJson α] : Except ε α → Json
  | .ok a => Json.mkObj [("ok", toJson a)]
  | .error e => Json.mkObj [("error", toJson e)]

/-- The finite policy table an `Env` is built from; an unmentioned script gets
`defaultPolicy` (pins everything, admits no destination). -/
abbrev EnvTable := List (ScriptId × Policy)
/-- An unmentioned script's policy: a destination nothing can equal with a script payer, so it pins everything. -/
def defaultPolicy : Policy :=
  { destination := { tag := 0, certKey := 0, payer := .key 0, payee := .key 0, noticePeriod := 0 }, carveOut := 0, minSweep := 0, consentKey := 0 }
def envOf (t : EnvTable) : Env :=
  ⟨fun s => match t.find? (fun r => r.1 == s) with
    | some r => r.2
    | none => defaultPolicy⟩

def stepCell (id : String) (v : StepView) (c : Channel) (st : Step) : Json :=
  Json.mkObj [("id", id), ("view", toJson v), ("channel", toJson c), ("step", toJson st),
    ("result", exceptJson (stepFn v c st))]
def txCell (id : String) (t : EnvTable) (tx : Tx) : Json :=
  Json.mkObj [("id", id), ("env", toJson t), ("tx", toJson tx), ("result", exceptJson (txFn (envOf t) tx))]

/-! ## The grid: every guarded comparison at −1 / = / +1, every step from every stage -/

def kAlice : Credential := .key 1
def kBob : Credential := .key 2
def consts0 : Constants := { tag := 1, certKey := 1, payer := kAlice, payee := kBob, noticePeriod := 10 }
def stages : List Stage := [.active 0, .active 40, .underNotice 40 110, .settled]
def balances : List Amount := [0, 30]

def viewsAt (c : Constants) (lower upper : Time) : List StepView :=
  [⟨[], [], lower, upper⟩, ⟨[c.payer], [], lower, upper⟩, ⟨[c.payee], [], lower, upper⟩, ⟨[c.payer, c.payee], [], lower, upper⟩]

def drawnOfStage : Stage → Nat
  | .active d => d
  | .underNotice d _ => d
  | .settled => 0

def certsAround (c : Constants) (target : Nat) : List SpendCert :=
  let spents := [target - 1, target, target + 1].eraseDups
  (spents.map fun s => ({ key := c.certKey, tag := c.tag, spent := s } : SpendCert)) ++
    [{ key := c.certKey + 1, tag := c.tag, spent := target + 1 }, { key := c.certKey, tag := c.tag + 1, spent := target + 1 }]

def amountsAround (b : Nat) : List Nat := [0, 1, b - 1, b, b + 1].eraseDups

def stepsFor (c : Channel) (upper : Time) : List Step :=
  let d := drawnOfStage c.stage
  let draws := (amountsAround c.balance).flatMap fun n => (certsAround c.consts (d + n)).map fun cert => Step.draw n cert
  let settles := (amountsAround c.balance).flatMap fun n => (certsAround c.consts (d + n)).map fun cert => Step.settle n cert
  let p := c.consts.noticePeriod
  [.fund 0, .fund 1, .fund 50] ++ draws ++
    [.notice (upper + p - 1), .notice (upper + p), .notice (upper + p + 1)] ++ settles ++
    [.withdraw, .reclaim, .mutual none, .mutual (some { c with balance := c.balance / 2, consts := { c.consts with payee := .key 3 } })]

def lowersFor : Stage → List Time
  | .underNotice _ t => [t - 1, t, t + 1]
  | _ => [50]

def grid : List Json := Id.run do
  let mut cells := []
  let mut i := 0
  for sg in stages do
    for b in balances do
      let c : Channel := { consts := consts0, stage := sg, balance := b }
      for lower in lowersFor sg do
        for v in viewsAt consts0 lower (lower + 5) do
          for st in stepsFor c (lower + 5) do
            cells := stepCell s!"grid.{i}" v c st :: cells
            i := i + 1
  return cells.reverse

/-! ## Seeded traces: a pseudo-random walk over one channel -/

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648
def pick {α : Type} (xs : List α) (s : Nat) (dflt : α) : α := xs.getD (s % xs.length) dflt

partial def trace (seed : Nat) (n : Nat) : List Json := Id.run do
  let mut s := seed
  let mut c : Channel := { consts := consts0, stage := .active 0, balance := 60 }
  let mut cells := []
  let mut lower := 20
  for i in [0:n] do
    s := lcg s
    let d := drawnOfStage c.stage
    let steps : List Step :=
      [.fund 0, .fund 7, .draw 5 ⟨1, 1, d + 5⟩, .draw 20 ⟨1, 1, d + 19⟩, .draw 20 ⟨1, 1, d + 20⟩, .draw 3 ⟨1, 2, d + 3⟩,
       .notice (lower + 5 + 10), .notice (lower + 5 + 9), .settle 4 ⟨1, 1, d + 4⟩, .settle 4 ⟨1, 1, d + 3⟩,
       .withdraw, .reclaim, .mutual none]
    let st := pick steps s .withdraw
    s := lcg s
    let v := pick (viewsAt consts0 lower (lower + 5)) s ⟨[], [], lower, lower + 5⟩
    cells := stepCell s!"trace.{seed}.{i}" v c st :: cells
    match stepFn v c st with
    | .ok (some c') => c := c'
    | .ok none => c := { consts := consts0, stage := .active 0, balance := 60 }
    | .error _ => pure ()
    s := lcg s
    lower := lower + (s % 40)
  return cells.reverse

/-! ## The transaction grid: the policy at its bounds, the keys, the tags -/

def sBob : Credential := .script 20
def chA (payee : Credential) : Channel :=
  { consts := { tag := 1, certKey := 1, payer := kAlice, payee := payee, noticePeriod := 10 }, stage := .active 0, balance := 100 }
def chB (payer : Credential) : Channel :=
  { consts := { tag := 2, certKey := 2, payer := payer, payee := .key 3, noticePeriod := 10 }, stage := .active 0, balance := 50 }

def txGrid : List Json := Id.run do
  let mut cells := []
  let mut i := 0
  for carve in [0, 2] do
    for minS in [0, 10] do
      let env : EnvTable := [(20, { destination := (chB sBob).consts, carveOut := carve, minSweep := minS, consentKey := 2 })]
      for n in [9, 10, 11, 40] do
        for m in [n - 3, n - 2, n - 1, n, n + 1] do
          for keys in [[], [1], [2]] do
            let tx : Tx := { steps := [(chA sBob, .draw n ⟨1, 1, 40⟩), (chB sBob, .fund m)], keySigners := keys, lower := 30, upper := 30 }
            cells := txCell s!"txgrid.{i}" env tx :: cells
            i := i + 1
      -- the key-signed sweep and the unsigned one
      for keys in [[], [2], [1]] do
        let tx : Tx := { steps := [(chA kBob, .draw 40 ⟨1, 1, 40⟩), (chB kBob, .fund 40)], keySigners := keys, lower := 30, upper := 30 }
        cells := txCell s!"txgrid.{i}" env tx :: cells
        i := i + 1
      -- a donation, settle-based releases, a duplicate tag, an unpinned destination, the audit's F01 impostor
      -- (Carol's tag, Mallory's certKey and payee), F02 (two script payees, one fund into a third payer's channel that
      -- both policies name), and the mutual branch (solo by keys; inside a batch; against a script participant)
      let underA : Channel := { chA sBob with stage := .underNotice 0 100 }
      let impostor : Channel := { chB sBob with consts := { (chB sBob).consts with certKey := 5, payee := .key 5 } }
      let chA30 : Channel := { chA (.script 30) with consts := { (chA (.script 30)).consts with tag := 3 } }
      let third : Channel := { consts := { tag := 4, certKey := 9, payer := .key 9, payee := .key 3, noticePeriod := 10 }, stage := .active 0, balance := 0 }
      let envF02 : EnvTable := [(20, { destination := third.consts, carveOut := 0, minSweep := 0, consentKey := 2 }), (30, { destination := third.consts, carveOut := 0, minSweep := 0, consentKey := 3 })]
      let keyed : Channel := chA kBob
      cells := txCell s!"txgrid.f02.{i}" envF02 { steps := [(chA sBob, .draw 3 ⟨1, 1, 40⟩), (chA30, .draw 3 ⟨1, 3, 40⟩), (third, .fund 3)], keySigners := [9], lower := 30, upper := 30 } :: cells
      cells := txCell s!"txgrid.f02solo.{i}" envF02 { steps := [(chA sBob, .draw 3 ⟨1, 1, 40⟩), (third, .fund 3)], keySigners := [9], lower := 30, upper := 30 } :: cells
      i := i + 2
      let extra : List Tx :=
        [{ steps := [(chB sBob, .fund 30)], keySigners := [], lower := 30, upper := 30 },
         { steps := [(underA, .settle 40 ⟨1, 1, 40⟩), (chB sBob, .fund 40)], keySigners := [], lower := 30, upper := 30 },
         { steps := [(underA, .settle 40 ⟨1, 1, 40⟩), (chB sBob, .fund 30)], keySigners := [], lower := 30, upper := 30 },
         { steps := [(underA, .settle 5 ⟨1, 1, 40⟩), (chB sBob, .fund 5)], keySigners := [], lower := 30, upper := 30 },
         { steps := [(chA sBob, .draw 20 ⟨1, 1, 40⟩), (chA sBob, .draw 20 ⟨1, 1, 40⟩), (chB sBob, .fund 40)], keySigners := [], lower := 30, upper := 30 },
         { steps := [(chA sBob, .draw 40 ⟨1, 1, 40⟩), ({ chB sBob with consts := { (chB sBob).consts with tag := 6 } }, .fund 40)], keySigners := [], lower := 30, upper := 30 },
         { steps := [(chA sBob, .draw 40 ⟨1, 1, 40⟩), (impostor, .fund 40)], keySigners := [5], lower := 30, upper := 30 },
         { steps := [(keyed, .mutual none)], keySigners := [1, 2], lower := 30, upper := 30 },
         { steps := [(keyed, .mutual (some { keyed with balance := 7 }))], keySigners := [1, 2], lower := 30, upper := 30 },
         { steps := [(keyed, .mutual none), (chB kBob, .fund 5)], keySigners := [1, 2, 3], lower := 30, upper := 30 },
         { steps := [(chA sBob, .mutual none)], keySigners := [1], lower := 30, upper := 30 },
         { steps := [(chA sBob, .mutual none)], keySigners := [1, 2], lower := 30, upper := 30 },
         { steps := [(chA sBob, .mutual (some { chA sBob with balance := 70 }))], keySigners := [1, 2], lower := 30, upper := 30 },
         { steps := [(chB sBob, .mutual none)], keySigners := [1, 3], lower := 30, upper := 30 },
         { steps := [(chB sBob, .mutual none)], keySigners := [2, 3], lower := 30, upper := 30 },
         { steps := [], keySigners := [], lower := 30, upper := 30 }]
      for tx in extra do
        cells := txCell s!"txgrid.{i}" env tx :: cells
        i := i + 1
  return cells.reverse

/-! ## The stories: fold the trunk, then every fork from the trunk prefix -/

structure TxReq where
  steps : List (Tag × Step)
  keySigners : List Key
  lower : Option Time
  upper : Option Time

structure StoryStep where
  slot : Option Nat := none
  seedRemove : List Tag := []
  seedAdd : List Channel := []
  policy : Option (ScriptId × Policy) := none
  tx : Option TxReq := none

structure Ledger where
  channels : List Channel
  env : EnvTable
  now : Nat

def getOpt (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok v => if v.isNull then none else some v
  | .error _ => none

def parseTxReq (j : Json) : Except String TxReq := do
  let stepsJ ← (← j.getObjVal? "steps").getArr?
  let steps ← stepsJ.toList.mapM fun p => do
    let arr ← p.getArr?
    if h : arr.size = 2 then
      let tag ← arr[0].getNat?
      let st : Step ← fromJson? arr[1]
      pure (tag, st)
    else throw "a step is a [tag, step] pair"
  let keys ← (← (← j.getObjVal? "keySigners").getArr?).toList.mapM Json.getNat?
  let lower ← match getOpt j "lower" with | some v => some <$> v.getNat? | none => pure none
  let upper ← match getOpt j "upper" with | some v => some <$> v.getNat? | none => pure none
  pure { steps, keySigners := keys, lower, upper }

def parseStoryStep (j : Json) : Except String StoryStep := do
  let slot ← match getOpt j "slot" with | some v => some <$> v.getNat? | none => pure none
  let seedAdd ← match getOpt j "seed" with
    | some sd => match getOpt sd "add" with
      | some a => (← a.getArr?).toList.mapM fun c => (fromJson? c : Except String Channel)
      | none => pure []
    | none => pure []
  let seedRemove ← match getOpt j "seed" with
    | some sd => match getOpt sd "remove" with
      | some a => (← a.getArr?).toList.mapM Json.getNat?
      | none => pure []
    | none => pure []
  let policy ← match getOpt j "policy" with
    | some p => do
      let arr ← p.getArr?
      if h : arr.size = 2 then
        let s ← arr[0].getNat?
        let pol : Policy ← fromJson? arr[1]
        pure (some (s, pol))
      else throw "a policy step is [script, policy]"
    | none => pure none
  let tx ← match getOpt j "tx" with | some t => some <$> parseTxReq t | none => pure none
  pure { slot, seedRemove, seedAdd, policy, tx }

structure Fork where
  id : String
  departs : Int
  steps : List StoryStep

structure Scenario where
  story : Nat
  seed : Ledger
  steps : List StoryStep
  forks : List Fork

def parseScenario (j : Json) : Except String Scenario := do
  let story ← (← j.getObjVal? "story").getNat?
  let seedJ ← j.getObjVal? "seed"
  let now ← match getOpt seedJ "now" with | some v => v.getNat? | none => pure 0
  let channels ← match getOpt seedJ "channels" with
    | some a => (← a.getArr?).toList.mapM fun c => (fromJson? c : Except String Channel)
    | none => pure []
  let env ← match getOpt seedJ "policies" with
    | some a => (← a.getArr?).toList.mapM fun p => do
      let arr ← p.getArr?
      if h : arr.size = 2 then
        let s ← arr[0].getNat?
        let pol : Policy ← fromJson? arr[1]
        pure (s, pol)
      else throw "a policy is [script, policy]"
    | none => pure []
  let steps ← (← (← j.getObjVal? "steps").getArr?).toList.mapM parseStoryStep
  let forks ← match getOpt j "forks" with
    | some a => (← a.getArr?).toList.mapM fun f => do
      let id ← (← f.getObjVal? "id").getStr?
      let departs ← (← f.getObjVal? "at").getInt?
      let steps ← (← (← f.getObjVal? "steps").getArr?).toList.mapM parseStoryStep
      pure ({ id, departs, steps } : Fork)
    | none => pure []
  pure { story, seed := { channels, env, now }, steps, forks }

def insertByTag (c : Channel) : List Channel → List Channel
  | [] => [c]
  | x :: xs => if c.consts.tag < x.consts.tag then c :: x :: xs else x :: insertByTag c xs

/-- Apply the results of an accepted transaction to the ledger; `none` when a
`mutual` produced a tag already on the ledger. -/
def applyResults (chs : List Channel) : List (Tag × Option Channel) → Option (List Channel)
  | [] => some chs
  | (tag, r) :: rest =>
    let chs' := chs.filter (fun c => c.consts.tag != tag)
    match r with
    | none => applyResults chs' rest
    | some c' => if chs'.any (fun c => c.consts.tag == c'.consts.tag) then none else applyResults (insertByTag c' chs') rest

def setPolicy (env : EnvTable) (s : ScriptId) (p : Policy) : EnvTable :=
  (env.filter (fun r => r.1 != s) ++ [(s, p)]).mergeSort (fun a b => a.1 ≤ b.1)

/-- One branch: the cells of its transaction steps, and the ledger it ends on. -/
def foldBranch (prefix_ : String) (l0 : Ledger) (steps : List StoryStep) : List Json × Ledger := Id.run do
  let mut l := l0
  let mut cells := []
  let mut i := 0
  for st in steps do
    if let some n := st.slot then l := { l with now := n }
    if st.seedRemove.length > 0 then l := { l with channels := l.channels.filter (fun c => !st.seedRemove.contains c.consts.tag) }
    for c in st.seedAdd do l := { l with channels := insertByTag c l.channels }
    if let some (s, p) := st.policy then l := { l with env := setPolicy l.env s p }
    if let some req := st.tx then
      let looked := req.steps.map fun (tag, st) => (l.channels.find? (fun c => c.consts.tag == tag)).map fun c => (c, st)
      if looked.all Option.isSome then
        let lower := req.lower.getD l.now
        let upper := req.upper.getD lower
        let tx : Tx := { steps := looked.filterMap id, keySigners := req.keySigners, lower := lower, upper := upper }
        cells := txCell s!"{prefix_}.{i}" l.env tx :: cells
        match txFn (envOf l.env) tx with
        | .ok rs =>
          match applyResults l.channels (List.zip (req.steps.map (·.1)) rs) with
          | some chs => l := { l with channels := chs }
          | none => pure ()
        | .error _ => pure ()
      else
        cells := Json.mkObj [("id", s!"{prefix_}.{i}"), ("note", "unknown tag: no Lean cell")] :: cells
    i := i + 1
  return (cells.reverse, l)

def foldScenario (sc : Scenario) : List Json := Id.run do
  -- the trunk, keeping the ledger after every step so a fork can depart from it
  let mut prefixes : Array Ledger := #[sc.seed]
  let mut l := sc.seed
  let mut cells := []
  let mut i := 0
  for st in sc.steps do
    let (cs, l') := foldBranch s!"s{sc.story}" l [st]
    -- re-index the single cell with the trunk position
    cells := cells ++ cs.map fun c => match c.getObjVal? "id" with
      | .ok _ => c.setObjVal! "id" (toJson s!"s{sc.story}.{i}")
      | .error _ => c
    l := l'
    prefixes := prefixes.push l
    i := i + 1
  for fk in sc.forks do
    let idx : Nat := (fk.departs + 1).toNat
    let from_ := prefixes.getD idx sc.seed
    let (cs, _) := foldBranch s!"s{sc.story}.f{fk.id}" from_ fk.steps
    cells := cells ++ cs
  return cells

def readScenarios (dir : System.FilePath) : IO (List Scenario) := do
  let entries ← dir.readDir
  let names := (entries.map (·.fileName)).qsort (· < ·)
  let mut out := []
  for name in names do
    if name.endsWith ".json" && name.length > 3 && (name.toList.headD ' ').isDigit then
      let text ← IO.FS.readFile (dir / name)
      match Json.parse text >>= parseScenario with
      | .ok sc => out := out ++ [sc]
      | .error e => throw (IO.userError s!"{name}: {e}")
  return out

def main : IO Unit := do
  let scenarios ← readScenarios ("../simulator/tally-scenarios" : System.FilePath)
  let stepCells := grid ++ (trace 7 40) ++ (trace 11 40) ++ (trace 23 40) ++ (trace 42 40)
  let txCells := txGrid ++ scenarios.flatMap foldScenario
  let doc := Json.mkObj [
    ("schema", "tally-trace/1"), ("version", 1),
    ("stories", toJson (scenarios.map (·.story))),
    ("stepCells", Json.arr stepCells.toArray),
    ("txCells", Json.arr txCells.toArray)]
  IO.println doc.compress

end Tally

#eval Tally.main
