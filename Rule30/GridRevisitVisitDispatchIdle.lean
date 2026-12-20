import Rule30.GridRevisitVisitDispatchCycle

/-!
The periodic source already clocks the western register during the initial approach. This gives an exact description at every elementary tick for all western rays.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Dispatch

variable {a n i t j r : Nat}

def idle (d : Nat) := (history.reverse.take d).reverse

theorem initial (i a : Nat) :
    Both (input i a 3 true) (port i) (i+16+1) 3 true a := by
  have h := arrival i (phase 3 a) true (drop (side 3 true a) 5)
  exact ⟨before (by unfold Saturate.cut;omega) h.1 h.2,untouched i a 3 true⟩

theorem partialClock (a j r : Nat) (l : r<12) :
    strip a (12*j+r)=fillTrace (idle r) (side 3 true (a+j)) := by
  let i := 12*j+r
  let x := steps (input i a 3 true) (12*j)
  have h : Both x (port i) (i+16+1-j) 3 true (a+j) :=
    (initial i a).visit (by unfold i;omega)
  have m := h.1.lead
  rw [Saturate.head,if_neg (by unfold i;omega),if_neg (by unfold i;omega)] at m
  have w := Live.split (x:=x) (n:=port i) (u:=idle r) (a:=history.reverse.drop r)
    (by rw [idle,List.reverse_reverse,List.take_append_drop];exact m)
  have z := w.1
  have s : (idle r).length=r := by
    rw [idle,List.length_reverse,List.length_take,List.length_reverse,
      show history.length=12 from rfl,Nat.min_eq_left (by omega)]
  rw [At,s] at z
  rw [limit a i _ (by unfold i;omega),steps_add,Repeat.before,z,h.2]

theorem instant (a t : Nat) :
    strip a t=fillTrace (idle (t%12)) (side 3 true (a+t/12)) := by
  have h := partialClock a (t/12) (t%12) (by omega)
  rw [show 12*(t/12)+t%12=t by omega] at h
  exact h

theorem countAll (a j : Nat) : strip a (12*j)=side 3 true (a+j) :=
  partialClock a j 0 (by decide)

theorem digits (a t p : Nat) :
    decode 3 true (idle (t%12)) (strip a t) p=(a+t/12)%2^p := by
  rw [instant]
  exact read _ _ _ _ _

end Dispatch

end Rule30.Grid.Revisit.Visit
