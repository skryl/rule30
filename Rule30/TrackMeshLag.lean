import Rule30.TrackMeshReply

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)

variable {u : Word} (h : u≠[]) {a j : Nat} {v : Word}

include h in
/-- The farther station never needs to know its distance from q.
The unmeasured, common lag is strictly less than five R. -/
theorem lag (z : epoch u+a=launch j v) :
    let R := 2^(limit j v)
    let q := depth j
    ∃T,stamp a q≤T ∧ T<stamp a q+5*R ∧
      ∀U V,Replies (place u) a q U V ↔ U=T ∧ V=U+2*R := by
  have p := full j v
  rw [←z] at p
  let r := 2^(limit j v)-epoch u
  have f : epoch u+r=2^(limit j v) :=
    Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) p.2)
  have x := (first h z f).1
  have l := x.1
  have b := x.later
  have q := TrackRay.deep j
  have d := TrackRay.near (limit j v)
  refine ⟨stamp r (depth (limit j v))+(depth (limit j v)-depth j),
    ?_,?_,fun _ _ => pair h z f⟩ <;> unfold stamp <;> omega

theorem even (j : Nat) (g : 0<j) (v : Word) :
    ∃x,0<x ∧ 2^(limit j v)=2*x := by
  have e : 0<limit j v := Nat.lt_of_lt_of_le g (Nat.le_add_right _ _)
  obtain ⟨k,f⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt e)
  exact ⟨2^k,Nat.two_pow_pos _,by rw [f,Nat.pow_succ,Nat.mul_comm]⟩

end Rule30.TrackMesh
