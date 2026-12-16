import Rule30.DoubleRelayBobbinTrackNineteenRun

/-! Every scheduled command bit, including the isolated high at command 906 on the 01 input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nineteen
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
set_option Elab.async false
variable {x y : Bool} {s : State} {w : Word} {t j n : Nat}

def bound (x y : Bool) := if x then (if y then 2 else 4) else 8
def expected (x y : Bool) (i : Nat) :=
  if x || y then if !x && i==4 then 2 else 0 else 7

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private theorem initial (x y : Bool) (h : x || y) (i : Fin (bound x y)) :
    bits x y i.val=expected x y i.val := by
  revert i
  cases x <;> cases y <;> first | contradiction | decide +kernel

private theorem quiet (h : x || y) (a : bound x y≤j) (b : Nat) :
    bit x y (date j+2*b)=false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,front,High]
  have u : lock x y≤date j := by
    cases x <;> cases y <;> simp [bound,lock,date] at a ⊢ <;> omega
  have d : lock x y%2=0 := by cases x <;> cases y <;> decide
  rw [show date j+2*b=lock x y+2*((date j+2*b-lock x y)/2) by unfold date at *;omega,
    Code.plus,reached x y h]
  exact forever _ _

theorem readout (x y : Bool) (j : Nat) (g : (x || y)=true ∨ j=0) :
    bits x y j=expected x y j := by
  by_cases h : (x || y)=true
  · by_cases a : j<bound x y
    · exact initial x y h ⟨j,a⟩
    have z := quiet h (Nat.le_of_not_gt a)
    change (bit x y (date j+2*5)).toNat+2*(bit x y (date j+2*0)).toNat+
      4*(bit x y (date j+2*10)).toNat=_
    rw [z 5,z 0,z 10]
    rw [expected,if_pos h]
    have f : (!x && j==4)=false := by
      cases x
      · simp [bound] at a
        simp [show j≠4 by omega]
      simp
    rw [f]
    rfl
  have p := g.resolve_left h
  have b : x=false ∧ y=false := by simpa using h
  obtain ⟨rfl,rfl⟩ := b
  subst j
  obtain ⟨u,v,w⟩ := triple
  rw [←front] at u v w
  rw [bits,show date 0=330 from rfl,u,v,w]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Nineteen
