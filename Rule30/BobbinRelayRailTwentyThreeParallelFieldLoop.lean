import Rule30.BobbinRelayRailTwentyThreeParallelFieldProgramPeriod
import Rule30.BobbinRelayRailTwentyThreeParallelFieldSelectSwitch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A comparison output is the physical carry for the next addition.
With zero operands an addition copies the carry into the pulse
counter and clears the carry. The comparison writes the complement
back, and the complete unread stock recurs. No controls are supplied
after initialization.
-/

namespace Field.Machine.Loop
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def program : Program := fun j =>
  if j%2=0 then .digit false false .up else .compare true

def stock := code program 0

def toggle (c : Bool) : Nat → Bool
  | 0 => c
  | k+1 => !toggle c k

structure Ready (x : Tape) (n : Nat) (c : Bool) : Prop where
  state : Running x n 0 c
  supply : drop x n=stock

variable {x : Tape} {n : Nat} {c : Bool}

theorem loop : stock=beforeStep false false .up (Select.load true stock) := by
  have e : ∀i,program (2+i)=program (0+i) := by
    intro i
    simp [program,show (2+i)%2=i%2 by omega]
  have t : code program 2=code program 0 :=
    Machine.same (f:=program) (g:=program) (j:=2) (k:=0) e
  have r : code program 1=Select.load true (code program 0) :=
    (openCode program 1).trans (congrArg (Select.load true) t)
  exact (openCode program 0).trans (congrArg (beforeStep false false .up) r)

theorem middle (hn : 2≤n) (h : Ready x n c) :
    Running (steps x 540) (n+800) c.toNat false ∧
      drop (steps x 540) (n+800)=Select.load true stock := by
  have d := h.supply.trans loop
  have p : Legal 0 .up (sum c false false) := by simp [Legal]
  have g := afterStep hn h.state d p
  cases c <;> exact g

theorem signal (hn : 2≤n) (h : Ready x n c) : steps x 549 (n+800)=c := by
  obtain ⟨p,d⟩ := middle hn h
  rw [show 549=540+9 by decide,steps_add,Select.contact p d]
  cases c <;> rfl

theorem round (hn : 2≤n) (h : Ready x n c) :
    Ready (steps x 588) (n+872) (!c) := by
  obtain ⟨p,d⟩ := middle hn h
  have z := Select.branch (by omega) p d
  rw [show 588=540+48 by decide,steps_add]
  have e : Select.test true (c.toNat==0)=(!c) := by cases c <;> rfl
  rw [e] at z
  exact ⟨z.1,z.2⟩

theorem turns (hn : 2≤n) (h : Ready x n c) (j : Nat) :
    Ready (steps x (588*j)) (n+872*j) (toggle c j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,toggle]
    exact round (by omega) ih

theorem boot (c : Bool) : Ready (input program c) 16 c :=
  ⟨(launch program c).1,(launch program c).2⟩

theorem report (c : Bool) (j : Nat) :
    Rule30.run (row (input program c)) (588*j+549) (-267-284*↑j)=toggle c j := by
  have g := signal (by omega) (turns (by decide) (boot c) j)
  rw [←steps_add,←ordinary] at g
  rw [show (-267:Int)-284*↑j=↑(588*j+549:Nat)-↑(16+872*j+800:Nat) by omega]
  exact g

set_option exponentiation.threshold 4096 in
theorem periodic :
    ∃m p,0<p ∧ m+p≤16+2^2064 ∧ ∀c,Repeats (input program c) m p := by
  have e : ∀i,program (2+i)=program (0+i) := by
    intro i
    simp [program,show (2+i)%2=i%2 by omega]
  have h : Valid program false 2 := by
    intro j hj
    have u : j=0 ∨ j=1 := by omega
    rcases u with rfl | rfl
    · simp [program,Op.permit,Legal]
    · trivial
  exact Machine.periodic program false 0 2 (by decide) e h

end Field.Machine.Loop

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
