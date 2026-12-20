import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderRound

/-!
An arbitrary straight-line sequence of conditional arithmetic rounds.
One physical flag is handed to the next operation. Operands are fresh
but no earlier operands or intermediate answers are copied into the
program. The two register roles advance six rays between instructions.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 6100
set_option maxHeartbeats 2500000

structure Instruction where
  invert : Bool
  low : Digit
  high : Word
abbrev Code := List Instruction
def Instruction.data (a : Instruction) := a.low::a.high
def Instruction.input (a : Instruction) (h : Bool) := h ^^ a.invert
def Instruction.out (a : Instruction) (h : Bool) := Joint.sum a.data (a.input h)
def Instruction.flag (a : Instruction) (h : Bool) := decide (a.out h≠0)
def Instruction.cost (a : Instruction) := 9+6*a.data.length

def wire : Code → List Op
  | [] => []
  | a::v => route (polarity a.data a.invert) (short a.data++wire v)
def ticks : Code → Nat
  | [] => 0
  | a::v => a.cost+ticks v
def width : Code → Nat
  | [] => 0
  | a::v => a.data.length+width v
def final (h : Bool) : Code → Bool
  | [] => h
  | a::v => final (a.flag h) v

def Running (x : Row) (t : Nat) (j : Int) (s : Code) (h : Bool) :=
  Cursor x t j (wire s) (entry false h)

def Trace (x : Row) (t : Nat) (j : Int) (h : Bool) : Code → Prop
  | [] => ray x t (j+8)=h
  | a::v =>
      ray x t (j+8)=h ∧
      ray x (t+9) (j+10)=now a.data (a.input h) ∧
      ray x (t+9) (j+14)=false ∧
      value x (t+9) (j+6) a.data.length=a.out h ∧
      Trace x (t+a.cost) (j+6) (a.flag h) v

theorem cost (s : Code) :
    (wire s).length=ticks s ∧ ticks s=9*s.length+6*width s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a s ih =>
    rw [wire,routeCost,List.length_append,shortLength,ih.1,ticks,
      Instruction.cost,width,List.length_cons]
    omega

variable {x : Row} {t : Nat} {j : Int} {s v : Code} {a : Instruction} {h : Bool}

theorem Running.read (g : Running x t j s h) : ray x t (j+8)=h := g.raw.2

theorem Running.step (g : Running x t j (a::v) h) :
    ray x (t+9) (j+10)=now a.data (a.input h) ∧
    ray x (t+9) (j+14)=false ∧
    value x (t+9) (j+6) a.data.length=a.out h ∧
    Running x (t+a.cost) (j+6) v (a.flag h) := by
  rw [Running,wire] at g
  obtain ⟨l,m,n,q⟩ := g.start (by simp [Instruction.data])
  rw [Nat.add_assoc] at q
  exact ⟨l,m,n,q⟩

theorem Running.trace (g : Running x t j s h) : Trace x t j h s := by
  induction s generalizing t j h with
  | nil => rw [Trace];exact g.read
  | cons a s ih =>
    obtain ⟨l,m,n,q⟩ := g.step
    rw [Trace]
    exact ⟨g.read,l,m,n,ih q⟩

theorem Running.after (g : Running x t j (s++v) h) :
    Running x (t+ticks s) (j+6*↑s.length) v (final h s) := by
  induction s generalizing t j h with
  | nil => simpa [ticks,final] using g
  | cons a s ih =>
    rw [List.cons_append] at g
    rw [ticks,final,List.length_cons,
      show j+6*↑(s.length+1:Nat)=j+6+6*↑s.length by omega,←Nat.add_assoc]
    exact ih g.step.2.2.2

theorem Running.last (g : Running x t j s h) :
    Rule30.run x (t+ticks s) (j+6*↑s.length+8-↑(t+ticks s:Nat))=final h s := by
  have a : Running x t j (s++[]) h := by simpa using g
  exact a.after.read

theorem tapeTail (a : 3∣t) (i : Int)
    (l : i≤ -(↑(36*(t+ticks s):Nat):Int)) :
    (∀k,k≤0 → ray x t k=Three.tape (wire s) k) → x i=Three.wall i := by
  intro y
  have f : Three.Tail (ray x t) (ticks s) (0+t) := by
    intro k e
    rw [Three.edge,Three.fixed (by omega),y _ (by omega)]
    have q : 3∣(wire s).length := by rw [(cost s).1,(cost s).2];omega
    have z := exterior (wire s) q (-↑k) (by rw [(cost s).1]; omega)
    rwa [install,if_pos (by omega)] at z
  have u := Three.rewindTail f (-i).toNat (by omega)
  simp only [Three.edge,ray,Rule30.run,Int.natCast_zero,Int.sub_zero,
    show -(↑(-i).toNat:Int)=i by omega] at u
  exact u

def compact (s : Code) := install (wire s)

theorem boot (s : Code) : Running (compact s) 0 0 s false := (ready _).cursor

theorem automatic (s : Code) :
    Trace (compact s) 0 0 false s ∧
    Rule30.run (compact s) (ticks s) (6*↑s.length+8-↑(ticks s))=final false s ∧
    (∀i,i≤ -(↑(36*ticks s:Nat):Int) → compact s i=Three.wall i) ∧
    Rule30.Pulse.Blank (compact s) 6 := by
  refine ⟨(boot s).trace,?_,?_,blank _⟩
  · simpa using (boot s).last
  intro i l
  apply exterior
  · rw [(cost s).1,(cost s).2];omega
  rwa [(cost s).1]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop
