import Rule30.TrackNeedleMove

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {u : Word} (h : u≠[]) {t j : Nat} {b : Bool} {v : Word}

theorem room (j : Nat) (v : Word) (r : Word) (l : r≠[]) :
    2*2^j<2^(limit (j+3) v)*body r := by
  have b : 1≤body r := by
    obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil l
    rw [Queue.body];omega
  have d := Nat.mul_le_mul_left (2^(limit (j+3) v)) b
  rw [Nat.mul_one] at d
  have a := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (show j+3≤limit (j+3) v from Nat.le_add_right _ _)
  rw [Nat.pow_add,show (2:Nat)^3=8 by decide] at a
  have := Nat.two_pow_pos j
  omega

include h in
theorem release (e : epoch u+t=launch j (b::v)) (w : Word) :
    let p := reading u
    let a := t+2^j
    let c := t+3*2^j
    let r := if b then w else []
    ∃n z,Settle p a c r n (decide (v++r=[])) ∧
      epoch u+z=launch (j+3) (v++r) ∧ z≤n ∧ n<z+2^(j+3) := by
  dsimp only
  have y := (measured e).2.2
  by_cases l : (if b then w else [])=[]
  · rw [l,List.append_nil]
    refine ⟨t+3*2^j,_,?_,y,?_⟩
    · rw [Settle,if_pos rfl]
      exact ⟨rfl,(decide_eq_true_iff).trans (empty h _ _ y).symm⟩
    have a := Nat.two_pow_pos j
    rw [Nat.pow_add,show (2:Nat)^3=8 by decide,choice]
    split <;> omega
  have r : b=true := by cases b <;> simp_all
  subst b
  simp only [if_true] at l ⊢
  have m : epoch u+(t+2^j)=launch (j+3) v := by rw [←Nat.add_assoc,e,short]
  have g := full (j+3) v
  rw [←m] at g
  let i := limit (j+3) v
  let n := t+2^j+2^i*body w
  have x := room j v w l
  have f : t+3*2^j<n := by unfold n i;omega
  have p : v++w≠[] := by simp [l]
  refine ⟨n,n,?_,?_,Nat.le_refl _,Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
  · rw [Settle,if_neg l]
    exact ⟨f,lands h _ l g.1 g.2,decide_eq_false p⟩
  rw [Queue.added,Nat.add_comm (2^i*body w),←m,Nat.add_assoc]

end Rule30.TrackNeedle
