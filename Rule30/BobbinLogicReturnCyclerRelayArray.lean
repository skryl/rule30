import Rule30.BobbinLogicReturnCyclerRelayPackets

/-! One result controls the whole continuation, with any finite
number of independent unbounded registers between controlled outputs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000

inductive ArrayCode
  | last (f : Bool → State)
  | more (f : Bool → Tape) (n : Nat) (tail : ArrayCode)

def target (b : Bool) : ArrayCode → State
  | .last f => f b
  | .more f n a => pre (f b++Reel.ticks 0 n) (target b a)

def still (n : Nat) := Action.rep [0] n

theorem sizeStill (n : Nat) : (still n).length=n := Reel.ticks_size 0 n

theorem stays (k n : Nat) :
    Sends (still k) (Reel.ticks 0 n) (still k) (Reel.ticks 0 n) := by
  apply Reel.copies
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    exact (show Sends [0] [0] [0] [0] from ⟨rfl,rfl⟩).thenRun ih

def laneStart (first b : Bool) := if first then rest b else still 31
def toLast (b : Bool) (p : Digit) := clear b++[p]

theorem lengthStart (first b : Bool) : (laneStart first b).length=31 := by
  cases first <;> cases b <;> rfl

def terminal (first : Bool) (f : Bool → State) := select fun b =>
  Drift.convert (laneStart first b) (toLast b (f b).write) (f b).ones
def gap (first : Bool) (f : Bool → Tape) := select fun b =>
  Drift.convert (laneStart first b) (still 31) (f b)

def program (first : Bool) : ArrayCode → Tape
  | .last f => terminal first f
  | .more f n a => gap first f++hold n++program false a

theorem deliver (b first : Bool) (a : ArrayCode) :
    Sends (signal b++laneStart first b) (program first a)
      (signal b++toLast b (target b a).write) (target b a).ones := by
  induction a generalizing first with
  | last f =>
    have t : (laneStart first b).length=(toLast b (f b).write).length := by
      rw [lengthStart]
      cases b <;> rfl
    exact (emitBoth b (fun c =>
      Drift.convert (laneStart first c) (toLast c (f c).write) (f c).ones)).thenRun
        (Drift.realizes _ _ _ t)
  | more f n a ih =>
    have g : Sends (signal b++laneStart first b) (gap first f)
        (signal b++still 31) (f b) :=
      (emitBoth b (fun c => Drift.convert (laneStart first c) (still 31) (f c))).thenRun
        (Drift.realizes _ _ _ (by rw [lengthStart,sizeStill]))
    exact (g.join ((both b n).thenRun (stays 31 n))).join (ih false)

theorem dispatch {b : Bool} {n : Nat} (h : n%5=label b) (a : ArrayCode) :
    turns ⟨4,fields true n++program true a⟩ 35=target b a := by
  have g := (empty h).join (deliver b true a)
  rw [List.nil_append] at g
  have c := Scale.closes (p:=4) (q:=(target b a).write) (i:=flow b)
    (a:=fields true n++program true a)
    (by rw [g.1,flow,toLast,List.cons_append,List.append_assoc])
  rw [g.2,show (flow b).length=35 by cases b <;> rfl] at c
  exact c

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
