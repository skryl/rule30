import Rule30.LampStopMeterReturnPrepare

/-!
A high-bit output of the recurrent dispatch reaches a fixed local
detector, while the dispatch continues. For a diagnostic single-site
change the same installation reports the forced value. No scheduled
edits are used by the ordinary branch.

The receiver is for a selected visit. Its initial western inverse
depends on the prior drive, and is not an alarm on arbitrary visits.
-/
namespace Rule30.Grid.Revisit.Visit.Dispatch.Return
open ForwardLoom.Bobbin.Relay
open Rail Profile TwentyThree.ArrayBit.Parallel Field
open Machine.Finite.Beacon
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
set_option Elab.async false

variable {a j k : Nat} {d accept : Bool}

def change (a j : Nat) (accept d : Bool) :=
  Machine.Finite.Beacon.Dispatch.set (run (load a j accept) (date j)) (pin j) d

def observation (a j : Nat) (accept d : Bool) :=
  Machine.Finite.Beacon.Dispatch.diagnostic (load a j accept) (date j) (pin j) d

theorem switched (h : a+17+j=sum false k) (d : Bool) :
    Ready (change a j accept d) (port j) (odd k) d := by
  intro i l
  rw [change,Machine.Finite.Beacon.Dispatch.set]
  by_cases w : i=8
  · subst i
    rw [if_pos (by unfold pin;omega)]
    cases odd k <;> cases d <;> decide
  rw [if_neg (by unfold pin;omega),live (accept:=accept) h _ l]
  have t : ∀z b c : Bool,∀r : Fin 20,r.val≠8 →
      (contact z b).testBit r=(contact z c).testBit r := by decide +kernel
  exact t _ _ _ ⟨i,l⟩ w

theorem landed (h : a+17+j=sum false k) :
    ∀z : Int,z≤↑(port j) → run (load a j accept) (date j+4) z=Landing.target (length j) accept z := by
  rw [run_add]
  apply restore (live (accept:=accept) h)
  intro z l
  rw [left _ _ _ (by unfold pin;omega),dock,if_pos l]

theorem diagnostic (h : a+17+j=sum false k) (d : Bool) :
    Cap.hit (observation a j accept d) ↔ d=accept := by
  have t : ∀z : Int,z≤↑(port j) → run (change a j accept d) 4 z=Landing.target (length j) accept z := by
    apply restore (switched (accept:=accept) h d)
    intro z l
    rw [change,Machine.Finite.Beacon.Dispatch.set,if_neg (by unfold pin;omega),
      left _ _ _ (by unfold pin;omega),dock,if_pos l]
  have e : 11<pin j := by unfold pin port Landing.east;omega
  exact Landing.change (landed (accept:=accept) h) (Nat.le_refl _) e t (issue (switched (accept:=accept) h d)).2

theorem alarm (h : a+17+j=sum false k) : Cap.rings (load a j accept) ↔ odd ((k+1)/2)=accept := by
  apply Landing.detect (landed (accept:=accept) h) (Nat.le_refl _)
  rw [run_add]
  exact (issue (live (accept:=accept) h)).2

/-- This visit reports the same high output that will be reused on
the next two launches, while every earlier ray remains intact. -/
theorem coupled (h : a+17+j=sum false k) :
    (Cap.rings (load a j accept) ↔ run (load a j accept) (date j) (pin j)=accept) ∧
    ∀t r : Nat,r≤35 → run (load a j accept) t (↑t-↑r+offset j)=strip a t r := by
  rw [input (accept:=accept) h]
  exact ⟨alarm h,rays a j⟩

end Rule30.Grid.Revisit.Visit.Dispatch.Return
