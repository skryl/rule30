import Rule30.PentaTollEastStrikeGridFifoSerialFrame

/-! A sweep on delimiter-coded pairs. Its two-bit internal state
distinguishes a tag, a literal bit and a copied history suffix.
A bounded initial decision selects the new header and the write. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
open Dispatch
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 710

def insert (extra log : Word) : Machine where
  Q := Bool × Bool
  memory := bit.pair bit
  start := (false,false)
  pull q b := if q.1 then (true,false) else if q.2 then (false,false) else (!b,b)
  send q b := if q.1 || q.2 || b then [b] else letters extra++false::log
  flush _ := []

theorem insertHistory (extra log h : Word) :
    (insert extra log).sweep (true,false) h=h := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    rw [Machine.read]
    exact congrArg (List.cons b) ih

theorem inserted (extra log w h : Word) :
    (insert extra log).step (body w h)=body (w++extra) (log++h) := by
  induction w with
  | nil =>
    rw [body,letters,List.nil_append,Machine.step,Machine.read,body,List.nil_append]
    change (letters extra++false::log)++(insert extra log).sweep (true,false) h=_
    rw [insertHistory,List.append_assoc,List.cons_append]
  | cons b w ih =>
    change (insert extra log).step (true::b::body w h)=true::b::body (w++extra) (log++h)
    rw [Machine.step,Machine.read,Machine.read]
    exact congrArg (List.cons true) (congrArg (List.cons b) ih)

def selectHead (z : Machine) (g : Bool → Machine) := fork z (fork (g false) (g true))

theorem vacant (z : Machine) (g : Bool → Machine) (h : Word) :
    (selectHead z g).step (body [] h)=z.step h := by
  rw [selectHead,body,letters,List.nil_append,left]

theorem present (z : Machine) (g : Bool → Machine) (b : Bool) (w h : Word) :
    (selectHead z g).step (body (b::w) h)=(g b).step (body w h) := by
  change (fork _ _).step (true::b::body w h)=_
  cases b
  · rw [right,left]
  rw [right,right]

def vacantOut (d q : Nat) (log : Word) := Window.ends (header d q none++false::log) []
def activeOut (d q : Nat) (b : Bool) (extra log : Word) :=
  (insert extra log).thenDo (Window.ends (header d q (some b)++[true,b]) [])

theorem removed (d q : Nat) (log h : Word) :
    (vacantOut d q log).step h=text d q [] (log++h) := by
  rw [vacantOut,Window.addEnds,List.append_nil,List.append_assoc,List.cons_append]
  rfl

theorem kept (d q : Nat) (b : Bool) (extra log w h : Word) :
    (activeOut d q b extra log).step (body w h)=text d q (b::(w++extra)) (log++h) := by
  rw [activeOut,Machine.composed,inserted,Window.addEnds,List.append_nil,List.append_assoc]
  rfl

def pop (d q : Nat) (log : Word) :=
  selectHead (vacantOut d q log) (fun b => activeOut d q b [] log)

theorem popped (d q : Nat) (log w h : Word) :
    (pop d q log).step (body w h)=text d q w (log++h) := by
  cases w with
  | nil => rw [pop,vacant,removed]
  | cons b w => rw [pop,present,kept,List.append_nil]

def branch (d q : Nat) (op : Op) (b : Bool) := match op with
  | none => pop d q (trace none (some b))
  | some c => activeOut d q b (push b c) (trace (some c) (some b))

def runOp (d q : Nat) (op : Op) :=
  selectHead (vacantOut d q (trace op none)) (branch d q op)

theorem doneOp (d q : Nat) (op : Op) (w h : Word) :
    (runOp d q op).step (body w h)=text d q (act op w) (trace op w.head?++h) := by
  cases w with
  | nil =>
    rw [runOp,vacant,removed]
    cases op <;> rfl
  | cons b w =>
    rw [runOp,present]
    cases op with
    | none => rw [branch,popped];rfl
    | some c => rw [branch,kept];rfl

theorem choiceWidth (z : Machine) (g : Bool → Machine) : (selectHead z g).memory.width=
    max z.memory.width (max (g false).memory.width (g true).memory.width+2)+2 := by
  rw [selectHead,Dispatch.cost,Dispatch.cost]

theorem bound (d q : Nat) (op : Op) : (runOp d q op).memory.width≤11 := by
  have a (log : Word) : (vacantOut d q log).memory.width=1 := rfl
  have b (n : Bool) (extra log : Word) : (activeOut d q n extra log).memory.width=3 := rfl
  have c (log : Word) : (pop d q log).memory.width=7 := by rw [pop,choiceWidth,a,b,b];decide
  have z (n : Bool) : (branch d q op n).memory.width≤7 := by
    cases op with
    | none => rw [branch,c];exact Nat.le_refl _
    | some u => rw [branch,b];decide
  rw [runOp,choiceWidth,a]
  have := z false
  have := z true
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Frame
