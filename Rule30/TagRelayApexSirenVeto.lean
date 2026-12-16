import Rule30.TagRelayApexSirenClamp
import Rule30.TagRelayApexSirenPhysical

/-! A single alteration at the sender prevents every later pulse.
Check even detector windows that straddle the intervention. -/
namespace Rule30.TagRelay.Apex.Siren.Clamp

def trial (x : Row) (t : Nat) := if t<34372 then run x t else run (erase x) (t-34372)

variable {x : Row}

theorem tail (x : Row) (t : Nat) : trial x (34760+t)=run (resume x) t := by
  rw [trial,if_neg (by omega),resume,←run_add,show 34760+t-34372=388+t by omega]

theorem near (g : Prepared x start) (t : Nat) (l : t≤34782) :
    trial x t sensor=run x t sensor := by
  rw [trial]
  split
  · rfl
  rename_i b
  have e : run x t=run (run x 34372) (t-34372) := by
    rw [←run_add,show 34372+(t-34372)=t by omega]
  rw [e]
  apply light_cone
  intro j _ r
  apply Classical.byContradiction
  intro ne
  have u := ((source g).2.1 j).mp ne
  unfold sensor at r
  omega

theorem denied (g : Prepared x start) (dense : Bool) (t : Nat) :
    ¬Drop.test dense (trial x) t := by
  intro h
  by_cases p : 34760≤t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le p
    apply refuses g dense u
    intro j l a
    have b := h _ l a
    rwa [Nat.add_assoc,tail] at b
  by_cases d : t≤31497
  · have a : Beacon.found false dense x t := by
      intro j l r
      change j<3286 at l
      rw [←near g _ (by omega)]
      exact h j l r
    obtain ⟨n,b,e⟩ := (sends g dense t).mp a
    unfold visit at b
    omega
  obtain ⟨j,a,b,c⟩ := Beacon.cover false (34760-t) (by omega) (by change _≤3263;omega)
  have m := Beacon.high false j a
  have u := (h j m.1 (Or.inr (Or.inr a))).trans m.2
  have y := (source g).2.2.2
  have z := (Beacon.frame y regular 0).blank
  rw [Stream.clock,run] at z
  rw [show t+j=34760+(t+j-34760) by omega,tail,z _ (by omega) (by omega)] at u
  contradiction

/-- The two runs differ first at the generated one. Four older zeros
remain. The edited trajectory has no detector match from tick zero. -/
theorem veto (g : Prepared x start) (dense : Bool) :
    (∀t<34372,trial x t=run x t) ∧
    (∀j,trial x 34372 j≠run x 34372 j ↔ j=180) ∧
    Prepared (run x 34760) queued ∧ Prepared (trial x 34760) zero ∧
    (∀t,¬Drop.test dense (trial x) t) ∧
    (∀n,Beacon.found false dense x (visit*(3+n)+2109)) := by
  have a := source g
  refine ⟨fun t l => if_pos l,?_,a.2.2.1,?_,denied g dense,?_⟩
  · have r : trial x 34372=erase x := by rw [trial,if_neg (by omega),Nat.sub_self,run]
    rw [r]
    exact a.2.1
  · have r := tail x 0
    rw [run] at r
    rw [r]
    exact a.2.2.2
  intro n
  exact (sends g dense _).mpr ⟨3+n,rfl,by omega⟩

end Rule30.TagRelay.Apex.Siren.Clamp
