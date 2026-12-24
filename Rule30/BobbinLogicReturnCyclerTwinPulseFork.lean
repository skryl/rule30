import Rule30.BobbinLogicReturnCyclerTwinPulseTransfer

/-! The two autonomous histories of Pulse can select arbitrary
continuations, including the next read of a separate unary operand.
All branch words are present at initialization. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Fork
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def path (b : Bool) : Tape := if b then pathTwo else drive 7
def exitPhase (b : Bool) : Digit := if b then 3 else 1
def trigger (b : Bool) : Tape := if b then [4,4] else []

/-- A packet emits one specified high in the chosen arm and
vanishes in the other. -/
def packet (arm : Bool) (d : Digit) : Tape :=
  ((if arm then
    [[0,0,0,3,3,1,1,1,0,1,0,4,4,2,1,4,3,1,0,3,2,0,3,1,0,0,0,1,0,0,2,2,1,0,0],
     [0,0,0,3,3,1,1,1,0,1,1,0,4,4,2,1,4,3,1,0,3,2,0,3,1,0,0,0,4,0,0,1,0],
     [0,0,0,1,1,1,0,0,3,1,2,4,3,4,2,0,1,1,1,4,3,1,4,3,2,2,0,3],
     [3,3,1,4,0,0,4,2,3,1,2,3,3,1,0,0,0,1,0,0,0,0,2,2,1,0,0],
     [0,0,0,3,3,1,1,1,0,0,4,4,2,1,4,3,1,0,3,2,0,3,1,0,0,0,1,0,0,0,2,2,1,0,0]]
  else
    [[0,0,0,0,2,2,2,1,1,0,0,0,1,4,1,0,2,2,0,4,2,1,1,0,0,2,0,1,1,0,0,1,4,1,0,0,0,2,0,0,0,1,1],
     [0,0,0,3,3,1,1,1,0,1,1,1,0,4,1,2,0,3,1,4,4,3,1,1,2,1,2,2,1,0,4,0,0,0,1,1,1,1,0,4,0,0,3],
     [0,0,0,3,3,1,1,1,0,1,1,0,4,1,2,1,4,1,4,4,0,3,1,1,4,3,1,1,2,2,2,0,4,1,0,3,1],
     [1,1,4,0,0,0,0,1,3,3,1,0,3,1,4,1,2,4,1,2,4,1,1,4,1,0,0,3,2,0,0,0,1,1,1,2,1,1,2,0,0,0,3],
     [1,1,0,0,0,3,4,3,4,1,4,1,2,0,3,1,4,3,1,1,2,2,2,0,4,4,2,2,2,0,0,0,0,1,1,1,0,0,3,0,0]]) : List Tape)[d.val]!

def joint (d : Digit) : Tape :=
  ([[1,1,0,0,0,3,3,1,1,0,3,1,1,2,4,1,1,1,4,3,4,0,0,3,1,0,1,1,1,0,0,0,0,1,0,0,0,2,2,1,0,0],
    [1,1,0,0,0,0,1,0,0,0,0,2,2,2,1,1,0,0,1,0,2,2,2,4,0,1,1,1],
    [1,1,0,0,0,0,3,3,1,1,0,3,4,1,1,1,4,3,4,0,0,3,1,0,1,1,1,0,0,0,0,4,0,0,1,0],
    [1,1,0,0,0,3,3,1,1,0,1,3,4,1,1,1,4,3,4,0,0,3,1,0,0,2,0],
    [0,0,0,3,3,1,1,1,0,0,4,4,3,1,1,0,2,1,2,4,3,1,0,0,0,2,4,4,0,0,0,1,1,1,1,0,4,0,0,3]] : List Tape)[d.val]!

theorem masks (b a : Bool) (d : Digit) :
    Sends (path b) (packet a d) (path b) (if b=a then [d] else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem ballot (b : Bool) (d : Digit) : Sends (path b) (joint d) (path b) [d] := by
  apply Reel.sound
  decide +revert +kernel

def bank (a : Bool) (w : Tape) := w.flatMap (packet a)

theorem opens (b a : Bool) (w : Tape) :
    Sends (path b) (bank a w) (path b) (if b=a then w else []) := by
  induction w with
  | nil =>
    rw [ite_self]
    exact Sends.empty _
  | cons d w ih =>
    have h := (masks b a d).join ih
    cases b <;> cases a <;> simpa [bank] using h

theorem emits (b : Bool) (w : Tape) : Sends (path b) (w.flatMap joint) (path b) w := by
  induction w with
  | nil => exact Sends.empty _
  | cons d w ih => exact (ballot b d).join ih

def bundle (p : Bool → Tape) (w : Tape) :=
  bank false (p false) ++ bank true (p true) ++ w.flatMap joint

theorem selected (p : Bool → Tape) (w : Tape) (b : Bool) :
    Sends (path b) (bundle p w) (path b) (p b ++ w) := by
  have h := ((opens b false (p false)).join (opens b true (p true))).join (emits b w)
  cases b <;> simpa [bundle] using h

def start (p : Bool → Tape) (w : Tape) (b : Bool) : State :=
  ⟨1,bundle p w ++ trigger b⟩

theorem choose (p : Bool → Tape) (w : Tape) (b : Bool) :
    turns (start p w b) 7=⟨exitPhase b,p b ++ w⟩ := by
  have g := selected p w b
  have j : (1:Digit)::act (trigger b) (path b)=path b++[exitPhase b] := by
    cases b
    · rw [show trigger false=[] from rfl,Action.none]; rfl
    rw [show trigger true=[4,4] from rfl,show path true=pathTwo from rfl,consumed.1]; rfl
  have d : below (trigger b) (path b)=[] := by
    cases b
    · exact (Sends.empty _).2
    exact consumed.2
  have h := Scale.joined g.1 j
  rw [g.2,d,List.append_nil,show (path b).length=7 by cases b <;> rfl] at h
  exact h

def prepare (f : Bool → State) (b : Bool) :=
  Drift.convert [exitPhase b] [(f b).write] (f b).ones

def issue (s : State) (w : Tape) : State := pre s.ones (send s.write w)

theorem advance (f : Bool → State) (b : Bool) :
    send (exitPhase b) (prepare f b)=f b := by
  have h := Drift.realizes [exitPhase b] [(f b).write] (f b).ones rfl
  have j := Scale.closes (p:=exitPhase b) (q:=(f b).write) (a:=prepare f b) (i:=[exitPhase b])
    (by rw [prepare,h.1];rfl)
  rw [prepare,h.2] at j
  exact j

theorem execute (f : Bool → State) (w : Tape) (b : Bool) :
    turns (start (prepare f) w b) 8=issue (f b) w := by
  rw [show (8:Nat)=7+1 from rfl,turns,choose]
  change send (exitPhase b) (prepare f b ++ w)=_
  rw [send.append,advance]
  rfl

def switches (b : Bool) : Word :=
  [false,false,false,false,b,false,false,false,false,b,false]

def literal (f : Bool → State) (w : Tape) (b : Bool) : Word :=
  Energy.literal 0 (bundle (prepare f) w) ++ switches b

theorem fixed (f : Bool → State) (w : Tape) (b : Bool) :
    (literal f w b).length=5*(bundle (prepare f) w).length+11 := by
  rw [literal,List.length_append,Energy.size]
  rfl

theorem initial (f : Bool → State) (w : Tape) (b : Bool) :
    scan 0 (literal f w b)=start (prepare f) w b := by
  rw [literal,scan.append,Energy.install]
  cases b <;> rfl

theorem run (f : Bool → State) (w : Tape) (b : Bool) (n : Nat) :
    let x := literal f w b
    read x (stamp x (8+n))=turns (issue (f b) w) n := by
  dsimp only
  rw [Fifo.exact,initial,turns.add]
  exact congrArg (fun s => turns s n) (execute f w b)

theorem raw (f : Bool → State) (w : Tape) (b : Bool) (n : Nat) :
    let x := literal f w b
    line source x (stamp x (8+n+1))=children (turns (issue (f b) w) n).ones := by
  dsimp only
  rw [stamp,produced,run]

theorem empties (f : Bool → State) (w : Tape) (b : Bool) :
    (∃t,line source (literal f w b) t = []) ↔ drains (issue (f b) w) := by
  rw [Fifo.halt,Depth.drop _ 8,initial]
  exact iff_of_eq (congrArg drains (execute f w b))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Fork
