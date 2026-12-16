import Rule30.TrackHeartbeatLiteral

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! The joint blank intervals are observable at the level of
the schedules alone. During each such interval the two physical
rhythms cannot both be maintained, even on separate schedules. -/

variable {x : Row} {a b z : Int} {p q : Nat} {f g : Nat → Nat}

def Free (f g : Nat → Nat) (W s t : Nat) :=
  ∀u,s≤u → u≤t → ¬Near f u W ∧ ¬Near g u W

theorem slot (o : Ordered f) (r : Ordered g) (u : Sparse f) (v : Sparse g)
    (a b z : Int) (p q W T : Nat) :
    ∃s,T≤s ∧ Free f g W s (horizon a b z p q s) := by
  obtain ⟨C,h⟩ := shortHorizon a b z p q
  apply Classical.byContradiction
  intro none
  apply gapPair o r u v C W T
  intro s l
  apply Classical.byContradiction
  intro quiet
  apply none
  refine ⟨s,l,fun t j k => ?_⟩
  have i := Nat.le_trans k (h s)
  exact ⟨fun b => quiet ⟨t,j,i,.inl b⟩,fun b => quiet ⟨t,j,i,.inr b⟩⟩

theorem joint (d : Center.Edge x z) (l : a<b) (hp : 0<p) (hq : 0<q)
    (o : Ordered f) (r : Ordered g) (u : Sparse f) (v : Sparse g) (W T : Nat) :
    ∃s,T≤s ∧ Free f g W s (horizon a b z p q s) ∧
      (Miss x a p s (horizon a b z p q s) ∨ Miss x b q s (horizon a b z p q s)) := by
  obtain ⟨s,h,k⟩ := slot o r u v a b z p q W T
  exact ⟨s,h,k,mismatch d l hp hq⟩

end Rule30.TrackHeartbeat
