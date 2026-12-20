import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakePlate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A passive countdown receiver. Every positive visit consumes one
period and leaves all its literal records unchanged. On the final
visit the high pin triggers a fresh low register. The single-pin
diagnostic can request this very same launch at any earlier visit,
or produce the other register by masking the last pin.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

theorem pin (h : Running x n i true) (d : drop x n=prefixTape plate s) :
    steps x 9 n=(i==0) := by
  apply zeroBit h
  exact (congrFun d 0).trans rfl

theorem unedited (h : Running x n i true) (d : drop x n=prefixTape plate s) :
    set x n (i==0)=steps x 9 := by
  funext j
  by_cases e : j=n
  · rw [e,set,RingScan.replace,if_pos rfl,pin h d]
  rw [set,RingScan.replace,if_neg e]

theorem switch (hn : 2≤n) (h : Running x n i true) (d : drop x n=prefixTape plate s) (b : Bool) :
    let y := steps (set x n b) 51
    Running y (n+90) (if b then 0 else i) ((!b) && (i==0)) ∧
    drop y (n+90)=fillTrace (stack 5) s := by
  by_cases a : b=(i==0)
  · rw [a,unedited h d]
    have g := ordinary hn h d
    dsimp only
    rw [←steps_add,show 9+51=60 by decide]
    by_cases z : i=0
    · subst i
      exact g
    simp only [beq_eq_false_iff_ne.mpr z,Bool.false_eq_true,if_false,Bool.not_false,Bool.true_and]
    exact g
  have g := altered (z:=(i==0)) hn (headTrace h) d
  cases b <;> by_cases z : i=0
  · subst i
    exact g
  · exact False.elim (a (beq_eq_false_iff_ne.mpr z).symm)
  · exact False.elim (a (beq_iff_eq.mpr z).symm)
  · simp only [beq_eq_false_iff_ne.mpr z] at g
    exact g

theorem visit (h : Running x n i true) (d : drop x n=prefixTape plate s) (l : j≤i) :
    Running (steps x (12*j)) n (i-j) true ∧
    drop (steps x (12*j)) n=prefixTape plate (fillTrace (stack j) s) ∧
    steps x (12*j+9) n=(i==j) := by
  have p : Running x n (j+(i-j)) true := by rw [Nat.add_sub_of_le l];exact h
  have f : drop (steps x (12*j)) n=prefixTape plate (fillTrace (stack j) s) := by
    rw [Repeat.before,show trace _ _ _=_ from p.pulses.split.1,d]
    exact shiftStock _ _ _
  refine ⟨p.delay,f,?_⟩
  rw [steps_add,pin p.delay f]
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  omega

theorem last (hn : 2≤n) (h : Running x n i true) (d : drop x n=prefixTape plate s) (a : Stable s) :
    let y := steps x (12*i+60)
    Running y (n+90) 0 false ∧ drop y (n+90)=s := by
  obtain ⟨p,t,_⟩ := visit h d (Nat.le_refl i)
  rw [Nat.sub_self] at p
  rw [stack,cycle a] at t
  have g := ordinary hn p t
  rw [stack,cycle a] at g
  rw [steps_add]
  exact g

theorem diagnostic (hn : 2≤n) (h : Running x n i true)
    (d : drop x n=prefixTape plate s) (a : Stable s) (l : j≤i) (b : Bool) :
    let y := steps (RingScan.replace (steps x (12*j+9)) n b) 51
    Running y (n+90) (if b then 0 else i-j) ((!b) && (i==j)) ∧
    drop y (n+90)=s := by
  obtain ⟨p,t,_⟩ := visit h d l
  rw [stack,cycle a] at t
  have g := switch hn p t b
  have e : (i-j==0)=(i==j) := by apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq];omega
  rw [stack,cycle a,e] at g
  rw [steps_add]
  exact g

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
