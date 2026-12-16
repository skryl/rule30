import Rule30.CouplerCorridor

/-! Exact reachable times, both available continuations, and
a lower bound for every terminal witness on one orbit. -/
namespace Rule30.Coupler.Corridor
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend
open Queue.Flare.Resend.Rise
open Center.Reverse (word)
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {x : Row} {D k t : Nat}

theorem Clear.start (h : Clear x D) : Port.Rest x (site 0) :=
  h.rest (Nat.zero_le _) (t:=0) (by omega) (by omega) (by unfold phaseAt;decide)

theorem Clear.intact (h : Clear x D) (l : k≤D) (q : Chain x 0 k t) :
    Neutral (run x t) (0+k) := by
  rw [Nat.zero_add]
  exact h.neutral l q.bounds.1 q.bounds.2 (aligned q)

theorem Clear.branch (h : Clear x D) (l : k<D) (q : Chain x 0 k t)
    {s : Nat} (u : s=29 ∨ s=40) : Chain x 0 (k+1) (t+s) := by
  apply Chain.step q (h.intact (Nat.le_of_lt l) q) u
  rw [nextAt,Nat.zero_add,←run_add]
  exact h.rest l (by have v := q.bounds;omega) (by have v := q.bounds;omega) ((aligned q).step u)

theorem Clear.times (h : Clear x D) (l : k≤D) :
    Chain x 0 k t ↔ 29*k≤t ∧ t≤40*k ∧ phaseAt k t := by
  constructor
  · intro q
    exact ⟨q.bounds.1,q.bounds.2,aligned q⟩
  rintro ⟨a,b,f⟩
  induction k generalizing t with
  | zero =>
    rw [show t=0 by omega]
    exact .start h.start
  | succ k ih =>
    have v : ∃ s, (s=29 ∨ s=40) ∧ 29*k+s≤t ∧ t≤40*k+s := by
      by_cases y : t≤40*k+29
      · exact ⟨29,Or.inl rfl,by omega,y⟩
      refine ⟨40,Or.inr rfl,?_,by omega⟩
      by_cases m : k=0
      · unfold phaseAt at f
        omega
      omega
    obtain ⟨s,z,u,g⟩ := v
    have p : phaseAt k (t-s) := by unfold phaseAt at *;omega
    have q := h.branch (by omega : k<D) (ih (by omega) (by omega) (by omega) p) z
    rwa [Nat.sub_add_cancel (by omega)] at q

theorem Clear.early (h : Clear x D) (l : t<40*D) : ¬lit (run x t) := by
  have q := (h.times (Nat.le_refl D) (t:=40*D)).mpr
    ⟨by omega,Nat.le_refl _,by unfold phaseAt;omega⟩
  exact q.quiet _ l

theorem Clear.late (h : Clear x D) (q : Chain x 0 k t)
    (u : ¬Neutral (run x t) (0+k)) :
    D<k ∧ 29*D<t :=
  have v : D<k := Nat.lt_of_not_ge (fun b => u (h.intact b q))
  ⟨v,by have a := q.bounds;omega⟩

theorem Clear.route (h : Clear x D) :
    Column.detects x ↔ ∃ k t, D<k ∧ 29*D<t ∧ Chain x 0 k t ∧ ∃ j≤6,
      opened (run x t) (site (0+k)) j ∧ ∃ i≥j,data (run x t) (site (0+k)) i := by
  rw [Rise.route h.start]
  constructor
  · rintro ⟨k,t,q,j,l,o,d⟩
    have u := h.late q (fun a => (a _ l).1 o)
    exact ⟨k,t,u.1,u.2,q,j,l,o,d⟩
  rintro ⟨k,t,_,_,p,g⟩
  exact ⟨k,t,p,g⟩

end Rule30.Coupler.Corridor
