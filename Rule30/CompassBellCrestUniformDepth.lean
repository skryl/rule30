import Rule30.CompassBellCrestUniformGraph

/-!
Use the first stable predecessor layer, often much earlier than
the general p^4 bound. This search concerns the table only.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
open Plan (Target)

variable {p : Target} (a : Pattern p)

def sameSize (d : Nat) := (a.layer d).length==(a.layer (d+1)).length

def stop := ((List.range (keys p).length).find? a.sameSize).getD (keys p).length

theorem bounded (d : Nat) : (a.layer d).length≤(keys p).length := by
  cases d <;> rw [layer] <;> exact List.length_filter_le _ _

theorem reaches : ∃ d<(keys p).length, a.sameSize d=true := by
  apply Classical.byContradiction
  intro h
  have g (k : Nat) (e : k≤(keys p).length) : k<(a.layer k).length := by
    induction k with
    | zero =>
      let z : Key p := ⟨p.mark,p.mark,p.mark,p.mark⟩
      have u := (a.initial z).mpr rfl
      rw [route,List.contains_iff_mem] at u
      exact List.length_pos_of_mem u
    | succ k ih =>
      specialize ih (by omega)
      have b := (a.nested k).length_le
      by_cases f : (a.layer k).length=(a.layer (k+1)).length
      · exact False.elim (h ⟨k,by omega,beq_iff_eq.mpr f⟩)
      omega
  exact Nat.not_le_of_lt (g _ (Nat.le_refl _)) (a.bounded _)

theorem fixed : a.stop<p.prog.size^4 ∧ a.layer a.stop=a.layer (a.stop+1) := by
  rw [←keyCount,stop]
  cases h : (List.range (keys p).length).find? a.sameSize with
  | none =>
    obtain ⟨k,l,u⟩ := a.reaches
    have b := List.find?_range_eq_none.mp h k l
    rw [u] at b;contradiction
  | some d =>
    obtain ⟨e,m,_⟩ := List.find?_range_eq_some.mp h
    exact ⟨List.mem_range.mp m,(a.nested d).eq_of_length (beq_iff_eq.mp e)⟩

theorem stable (d : Nat) (l : a.stop≤d) : a.layer d=a.layer a.stop := by
  induction d with
  | zero => rw [show a.stop=0 by omega]
  | succ d ih =>
    by_cases h : a.stop=d+1
    · exact congrArg _ h.symm
    rw [layer,ih (by omega)]
    exact a.fixed.2.symm.trans rfl

theorem limit (d : Nat) (z : Key p) (h : a.route d z=true) : a.route a.stop z=true := by
  by_cases e : a.stop≤d
  · rw [route,a.stable d e] at h;exact h
  have g (j : Nat) (l : d≤j) : a.route j z=true := by
    induction j with
    | zero => rwa [show 0=d by omega]
    | succ j ih =>
      by_cases f : d=j+1
      · rwa [←f]
      exact a.grows _ _ (ih (by omega))
  exact g _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
