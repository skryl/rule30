import Rule30.ForwardLoomRejoinReceive

/-! A later mark breaks the same stationary clock. This includes
the case that no later mark ever occurs. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched Watched.Control

def verdict (b : Bool) (w : Word) := first (!b) w
def sendAt (i : Nat) := 1758+date i

theorem startPhase (b flip : Bool) (w : Word) :
    Result (again b flip w) w (verdict (b ^^ flip) w) := respond w (phase b flip)

theorem clock (b flip : Bool) (w : Word) : Clocked (again b flip w) :=
  clock_from (exit b flip) (cadence _)

variable {b flip : Bool} {w : Word} {i : Nat}

theorem later (e : verdict (b ^^ flip) w=some i) :
    Sent (again b flip w) (date i) ∧ firstGap (again b flip w) (date i) ∧
      Missing (again b flip w) (10*i+10) := by
  have t := startPhase b flip w
  rw [e,Result] at t
  have g := t.1
  rw [show date i=2*(10*i+10) by unfold date shift;omega] at g
  obtain ⟨m,j⟩ := (clock b flip w).both g
  exact ⟨t,(show date i=2*(10*i+10) by unfold date shift;omega).symm ▸ j,m⟩

theorem never (e : verdict (b ^^ flip) w=none) :
    ¬doubleLow (again b flip w) ∧ ∀j,beat (again b flip w) j=true := by
  have t := startPhase b flip w
  rw [e,Result] at t
  obtain ⟨z,a,g⟩ := t
  have h := (clock b flip w).intact (mt g.eventual.mp a.silent)
  refine ⟨?_,h⟩
  rintro ⟨j,u⟩
  exact Bool.false_ne_true ((adjacent u).symm.trans (h _))

theorem positive (e : verdict b w=some i) :
    firstGap (input b w) (sendAt i) ∧ flag (run (input b w) (sendAt i))=[true,true] := by
  have k := later (b:=b) (flip:=false) (by simpa using e : verdict (b ^^ false) w=some i)
  refine ⟨(handoff b w).loud k.2.1,?_⟩
  rw [sendAt,run_add,(handoff _ _).eq]
  exact k.1.2

theorem negative (e : verdict b w=none) : ¬doubleLow (input b w) :=
  (handoff b w).quiet (never (b:=b) (flip:=false) (by simpa using e : verdict (b ^^ false) w=none)).1

end Rule30.ForwardLoom.Rejoin
