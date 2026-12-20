import Rule30.BobbinRelayRailTwentyThreeParallelFieldProgramRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Literal finite programs. Every list uses the same 20-ray periodic
material after a finite patch. One test block has a common 12-tick
history, then three regular pulses. Each digit has 45 regular pulses.
This also gives an explicit bound for the cut of the patch.
-/

namespace Field.Machine
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Finite

abbrev Script := List Op

def widthOf : Script → Nat
  | [] => 0
  | a::p => a.size+widthOf p

def cost : Script → Nat
  | [] => 0
  | a::p => a.ticks+cost p

def emit : Script → Tape → Tape
  | [],s => s
  | a::p,s => a.emit (emit p s)

def evaluate : Script → Registers → Registers
  | [],r => r
  | a::p,r => evaluate p (a.change r)

def valid : Script → Registers → Prop
  | [],_ => True
  | a::p,r => a.permit r ∧ valid p (a.change r)

variable {x s : Tape} {n i : Nat}

theorem execute (p : Script) (r : Registers) (hn : 2≤n)
    (h : Running x n r.pulses r.data) (d : drop x n=emit p s) (l : valid p r) :
    Running (steps x (cost p)) (n+widthOf p) (evaluate p r).pulses (evaluate p r).data ∧
    drop (steps x (cost p)) (n+widthOf p)=s := by
  induction p generalizing x n r with
  | nil => exact ⟨h,d⟩
  | cons a p ih =>
    obtain ⟨m,t⟩ := Op.execute a r hn h d l.1
    rw [cost,steps_add,widthOf,←Nat.add_assoc,evaluate]
    exact ih _ (by omega) m t l.2

theorem later (w : List Bool) (s : Tape) : drop (prefixTape w s) (width w)=s := by
  funext j
  exact late _ _ _

theorem restore (h : drop x i=Ripple.tail) (u : Trace) (m : u.length%12=0) :
    drop (Repeat.unscan u x) (i+20*u.length)=Ripple.tail := by
  have g := Ripple.clear (k:=0) h u
  rw [Nat.zero_add,Ripple.wheel,m] at g
  exact g

theorem after (a : Op) (h : drop x i=Ripple.tail) :
    drop (a.emit x) (a.size+(i+20*a.ticks))=Ripple.tail := by
  cases a with
  | digit p q t =>
    rw [Op.emit,Op.size,Op.ticks,beforeStep,Rec.split,←(shape p q t).2,later]
    exact restore h (stack 45) (by rw [stack,train_size])
  | compare b =>
    have r : drop (reserve 3 x) (i+720)=Ripple.tail := restore h (stack 3) (by decide)
    have e : drop (prefixTape Select.finish (reserve 3 x)) (56+(i+720))=Ripple.tail := by
      rw [Rec.split,←show width Select.finish=56 by rfl,later]
      exact r
    have m : (Select.lead b).length=12 := by cases b <;> rfl
    have u := restore e (Select.lead b) (by rw [m])
    rw [m] at u
    rw [Op.emit,Op.size,Op.ticks,Select.load,
      show 72+(i+20*48)=16+((56+(i+720))+20*12) by omega,Rec.split,Rec.tail]
    exact u

theorem clear (p : Script) (h : drop x i=Ripple.tail) :
    drop (emit p x) (widthOf p+(i+20*cost p))=Ripple.tail := by
  induction p with
  | nil => simpa [emit,widthOf,cost] using h
  | cons a p ih =>
    rw [emit,widthOf,cost,
      show a.size+widthOf p+(i+20*(a.ticks+cost p))=
        a.size+(widthOf p+(i+20*cost p)+20*a.ticks) by omega]
    exact after a ih

end Finite
end Field.Machine

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
