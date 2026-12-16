import Rule30.TrackQuorumGateRead

/-! Sharp state count for isolating a phase by reads of
individual independent coordinates. The three-state upper bound
uses one actual Rule 30 cell at each tick. The two-state lower
bound allows unrestricted Boolean recodings of the same probes. -/
namespace Rule30.TrackQuorum.Gate
open Rotor.Front.Pair.Compass
open Queue (panel)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable (p : CTS.Program) (n r s : Nat)

theorem high (u : Nat) (h : trace p n r s u=true) :
    ∃i,i≤n ∧ u=date p n r i := by
  by_cases a : assigned p n r u
  · exact ⟨_,a⟩
  rw [blank _ _ _ _ _ a] at h
  contradiction

theorem early (u : Nat) (l : u<date p n r n) (h : trace p n r s u=true) : u%3=2 := by
  obtain ⟨i,_,rfl⟩ := high p n r s u h
  have a : i≠n := by intro e;rw [e] at l;omega
  rw [residue,target,if_neg a]

theorem late (u : Nat) (l : date p n r n<u) : trace p n r s u=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,b,rfl⟩ := high p n r s u h
  rcases Nat.eq_or_lt_of_le b with rfl|g
  · omega
  have := increasing p n r i n g
  omega

theorem result (u : Nat) :
    fires (trace p n r s) u=true ↔ u=date p n r n ∧ s%2^(n+1)=r%2^(n+1) := by
  have neg (b : Bool) : (!b)=true ↔ b=false := by cases b <;> decide
  have l : date p n r n%3=1 := by rw [residue,target,if_pos rfl]
  rw [exclusive _ _ (early p n r s) l (late p n r s) u,←zeroCoord p n r s,
    probe _ _ _ _ _ (Nat.le_refl _),if_pos rfl,neg]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,fun i h => ?_⟩
    by_cases e : i=n
    · rwa [e]
    have v := c _ (increasing p n r i n (by omega))
    rwa [probe _ _ _ _ _ (by omega),if_neg e] at v
  rintro ⟨a,b⟩
  refine ⟨a,b _ (by omega),fun v h => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro w
  obtain ⟨i,e,rfl⟩ := high p n r s v w
  have g : i≠n := by intro d;rw [d] at h;omega
  rw [probe _ _ _ _ _ e,if_neg g,b _ (by omega)] at w
  contradiction

theorem minimal (l : 2≤n) (m : TwoState.Machine) (t : Nat)
    (h : TwoState.hit m (trace p n r) s t=true) :
    ∃u,u%2^(n+1)≠s%2^(n+1) ∧ ∃v,v≤t ∧ TwoState.hit m (trace p n r) u v=true :=
  TwoState.obstruction (panel p) (fun _ => delay n r) (unary p n r)
    (n+1) s t (by omega) h

end Rule30.TrackQuorum.Gate
