import Rule30.CompassGrowthCounterSwitchCut

/-!
The same all-time halting equivalence after an intermediate PC edit.
A complete stable cycle remains to resolve either future.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch.Cut
open Stop (detector)

variable {k : Nat} {p : Program k} {m : Money} {t : Nat} {v : Bool} {z : Row}
  (w : Cut p m t v z)
include w

theorem kept {i j : Nat} (a : endCycle k m≤i) (l : i≤j) (h : j≤count k m)
    (d : Seen (k:=k) m t z i=false) : Seen (k:=k) m t z j=false := by
  have f := w.early
  induction j with
  | zero => rw [show 0=i by omega];exact d
  | succ j ih =>
    by_cases e : j+1=i
    · rw [e];exact d
    rw [w.gate (by omega) h,ih (by omega) (by omega),retention p m j (spent p m (by omega))]

theorem high {i : Nat} (a : endCycle k m≤i) (l : i≤limit k m)
    (g : Seen (k:=k) m t z (limit k m)=true) : Seen (k:=k) m t z i=true := by
  cases d : Seen (k:=k) m t z i
  · have f := w.kept a l (Nat.le_succ _) d
    rw [g] at f
    contradiction
  rfl

theorem restores (g : Seen (k:=k) m t z (limit k m)=true) {i : Nat}
    (a : endCycle k m≤i) : transition p m i true=true := by
  have d := w.early
  have e := end_eq (k:=k) m
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases f : i<limit k m
    · have h := w.high (i:=i+1) (by omega) f g
      rw [w.gate (by omega) (Nat.lt_succ_of_lt f),w.high a (by omega) g] at h
      exact h
    rw [same p m (by omega : limit k m≤i)]
    exact ih _ (by omega) (by omega)

theorem stable :
    Seen (k:=k) m t z (count k m)=Seen (k:=k) m t z (limit k m) := by
  have a := w.early
  have f := end_eq (k:=k) m
  rw [count,w.gate (by omega) (Nat.lt_succ_self _)]
  cases g : Seen (k:=k) m t z (limit k m)
  · exact retention p m _ (spent p m (by omega))
  exact w.restores g (by omega)

theorem dark (g : Seen (k:=k) m t z (count k m)=false) :
    (onward p m t v (count k m)).pc=none := by
  have a := w.early
  have f := end_eq (k:=k) m
  have l : t≤limit k m := by omega
  rw [w.stable] at g
  by_cases r : (onward p m t v (limit k m)).pc=none
  · exact onward_fixed p m t v l (Nat.le_succ _) r
  have u := (w.matchesAt l (Nat.le_succ _)).1 r
  have d : release p m (limit k m) false=true := (released p m _ _).mpr
    ⟨guard p (bound k m+1),spent p m (by omega),rfl⟩
  rw [count,onward_step _ _ _ _ l,u,g,progress]
  dsimp only
  rw [if_pos d]

theorem bright (g : Seen (k:=k) m t z (count k m)=true) {i : Nat}
    (l : count k m≤i) : onward p m t v i=candidate p m i true := by
  have a := w.early
  have f := through (k:=k) m
  have r : t≤count k m := by omega
  have b : onward p m t v (count k m)=candidate p m (count k m) true := by
    have d : (onward p m t v (count k m)).pc≠none := by
      intro q
      have c := ((w.matchesAt r (Nat.le_refl _)).2 q).2
      rw [g] at c
      contradiction
    have e := (w.matchesAt r (Nat.le_refl _)).1 d
    rw [g] at e
    exact e
  induction i with
  | zero => rw [show 0=count k m by omega];exact b
  | succ i ih =>
    by_cases h : i+1=count k m
    · rw [h];exact b
    have q : release p m i true≠true := (not_congr (released p m _ _)).mpr (by simp)
    rw [w.stable] at g
    rw [onward_step _ _ _ _ (by omega),ih (by omega),progress,
      w.restores g (by omega : endCycle k m≤i)]
    dsimp only
    rw [if_neg q]

theorem complete :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (candidate p m t v) ↔
      detector.eventually z := by
  rw [w.event]
  constructor
  · rintro ⟨j,h⟩
    have e : (onward p m t v (t+j)).pc=none := by
      rw [onward,Nat.add_sub_cancel_left];exact (stopped p _).mp h
    cases g : Seen (k:=k) m t z (count k m)
    · rfl
    have d := onward_fixed p m t v (Nat.le_add_right t j)
      (Nat.le_max_left (t+j) (count k m)) e
    rw [w.bright g (Nat.le_max_right _ _)] at d
    cases d
  intro g
  exact ⟨count k m-t,(stopped p _).mpr (w.dark g)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch.Cut
