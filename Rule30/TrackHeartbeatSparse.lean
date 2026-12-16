import Rule30.TrackHeartbeatRate

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A factor of eight per command is too fast a growth in the
spacing between admissions for either raw bit value. -/

variable {x : Row} {z : Int} {f : Nat → Nat}

def Sparse (f : Nat → Nat) := ∃D,∀j,8^j≤f (j+1)*D

theorem incompatible (e : Sparse f) (q : ∃K,∀j,f j≤4^j*K) : False := by
  obtain ⟨D,h⟩ := e
  obtain ⟨K,l⟩ := q
  let j := 4*K*D
  have u := Nat.le_trans (h j) (Nat.mul_le_mul_right D (l (j+1)))
  rw [show (8:Nat)=4*2 by decide,Nat.mul_pow,Nat.pow_succ 4,Nat.mul_assoc (4^j) 4,
    Nat.mul_assoc (4^j) (4*K)] at u
  have o := Nat.mul_lt_mul_of_pos_left (show j<2^j from Nat.lt_two_pow_self)
    (show 0<4^j from Nat.pow_pos (by decide))
  exact Nat.not_le_of_lt o u

theorem stray (d : Center.Edge x z) (m : Ordered f) (e : Sparse f)
    (i : Int) (b : Bool) (W T : Nat) :
    ∃t,T≤t ∧ run x t i=b ∧ ∀j,t+W<f j ∨ f j+W<t := by
  apply Classical.byContradiction
  intro v
  apply incompatible e
  apply rate (i:=i) (W:=W) (T:=T) (b:=b) d m
  intro t h g
  apply Classical.byContradiction
  intro none
  refine v ⟨t,h,g,fun j => ?_⟩
  by_cases l : t+W<f j
  · exact .inl l
  exact .inr (Nat.lt_of_not_le fun a => none ⟨j,by omega,a⟩)

end Rule30.TrackHeartbeat
