import Rule30.HiddenTileElmCross
import Rule30.DoubleTapeRemoteAlarm

/-! The Elm crossing lemmas also apply to the final packet of a finite
rewrite train. Observe six sites east of the old receiver center. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open HiddenTile HiddenTile.Elm
open HiddenTile.Fir (view)
variable {x : Row} {m t : Nat}

def offset (m : Nat) : Int := -120*↑m+6

theorem arrival (h : Lane .left x 0 0) (l : 0<m) (r : t≤820*m-18) :
    (run x t (offset m)≠bit (95+offset m+10*↑t) ↔ t=820*m-18) ∧
    (t≤820*m-40 → (detector.fires (shift (run x t) (offset m)) ↔ t=820*m-40)) := by
  obtain ⟨j,u,rfl,f⟩ : ∃j u,t=41*j+u ∧ u<41 := ⟨t/41,t%41,by omega,by omega⟩
  let a : Int := -47*↑j
  let p : Int := offset m-↑(41*j:Nat)
  let y := frame x (41*j)
  have v : Lane .left y (41*j) a := by
    have z := (h.left j).1
    simpa [a,y] using z
  have w : shift (run x (41*j+u)) (offset m)=view (run y u) p := by
    funext i
    have e : y=shift (run x (41*j)) (41*j) := rfl
    rw [e,translated,←run_add,view,shift,shift]
    congr 1
    unfold p
    omega
  have z := congrFun w 0
  rw [view,shift,Int.add_zero,Int.zero_add] at z
  rw [z,w,bit.same (i:=95+offset m+10*↑(41*j+u:Nat))
    (j:=95+(p-a)+10*↑u) (by unfold p a;omega)]
  by_cases q : j+1=20*m
  · have d : p=a := by unfold p a offset;omega
    rw [d,Int.sub_self,Int.add_zero,Slab.approaching v (by omega)]
    refine ⟨by omega,fun g => ?_⟩
    rw [Slab.enters v (by omega)]
    omega
  have d : p≤a-6 := by unfold p a offset;omega
  rw [Slab.quiet v f (Or.inl (by omega))]
  exact ⟨iff_of_false (by simp) (by omega),fun _ => iff_of_false (Slab.clear v f d) (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Remote.Beat
