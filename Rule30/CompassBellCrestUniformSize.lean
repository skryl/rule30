import Rule30.CompassBellCrestUniformExample

/-!
A small symbolic certificate for the example's installation size.
It avoids evaluating the whole graph in the proof kernel.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
open Plan (Target)

theorem enough {p : Target} (a : Pattern p) {d : Nat}
    (h : a.layer d=a.layer (d+1)) : a.stop≤d := by
  by_cases l : (keys p).length≤d
  · rw [keyCount] at l
    exact Nat.le_trans (Nat.le_of_lt a.fixed.1) l
  rw [stop]
  cases e : (List.range (keys p).length).find? a.sameSize with
  | none =>
    have g := List.find?_range_eq_none.mp e d (by omega)
    rw [sameSize,h,show ((a.layer (d+1)).length==(a.layer (d+1)).length)=true by simp] at g
    contradiction
  | some k =>
    by_cases u : d<k
    · have g := (List.find?_range_eq_some.mp e).2.2 d u
      rw [sameSize,h,show ((a.layer (d+1)).length==(a.layer (d+1)).length)=true by simp] at g
      contradiction
    exact Nat.le_of_not_gt u

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Double

set_option maxHeartbeats 3000000 in
private theorem immediate (z : Key target) :
    ¬Good z ↔ z.q=target.mark ∨ ∃ t∈scheme.children z,t.q=target.mark := by
  rcases z with ⟨q,r,n,j⟩
  unfold Good
  revert q r n j
  decide +kernel

theorem next (z : Key target) : scheme.route 1 z=true ↔ ¬Good z := by
  rw [show 1=0+1 by decide,scheme.next,immediate]
  simp only [scheme.initial]

theorem fixed : scheme.layer 1=scheme.layer 2 := by
  have g : scheme.gate (scheme.layer 0)=scheme.gate (scheme.layer 1) := by
    funext z
    have h (d : Nat) : scheme.gate (scheme.layer d) z=true ↔ scheme.route (d+1) z=true := by
      rw [Pattern.route,List.contains_iff_mem,Pattern.layer,List.mem_filter,
        and_iff_right (key _ _)]
    rw [Bool.eq_iff_iff,h,h]
    constructor
    · exact scheme.grows 1 z
    intro a
    apply (next z).mpr
    intro b
    rcases (scheme.next 1 z).mp a with e|⟨u,l,j⟩
    · exact (immediate z).mpr (.inl e) b
    have f := (growth [z] (by
      intro v m
      rw [List.mem_singleton] at m
      rwa [m])).2
    exact (next u).mp j (f _ (by simpa using l))
  change (keys target).filter (scheme.gate (scheme.layer 0))=
    (keys target).filter (scheme.gate (scheme.layer 1))
  rw [g]

theorem size : scheme.stop=1 := by
  have u := scheme.enough fixed
  have g := scheme.fixed.2
  by_cases e : scheme.stop=0
  · rw [e] at g
    let z : Key target := ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩
    have h := (next z).mpr (by unfold Good z;decide)
    rw [Pattern.route,←g] at h
    have v := (scheme.initial z).mp h
    exact False.elim ((by decide : z.q≠target.mark) v)
  omega

private theorem budget (a : Pattern target) (h : a.stop=1) (w : Pulse.Word) (l : w.length=2) :
    (a.deck.code.data w).length=21358 := by
  rw [(a.deck.budget w).2.2.2,Padded.offset,l,show a.deck.height=2 by change a.stop+1=2;rw [h]]
  decide

theorem patch :
    (scheme.deck.code.data active).length=21358 ∧
    (scheme.deck.code.data quiet).length=21358 :=
  ⟨budget scheme size active rfl,budget scheme size quiet rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Double
