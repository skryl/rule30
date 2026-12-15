import Rule30.WatchHeadCanalDockSeedMerge

/-! A full two-bit alphabet, the singleton tapes, and the empty
tape on one orbit. The first aperture itself is unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Compass.Pulse (Word)

theorem firstGate (a : Bool) (v : Word) :
    let w := a::v
    let x := sender w
    let u := first a v
    let t := 2*u
    x.RawMove (Fast.shape prog) (x.row 0) u ∧
    x.State (CTS.next (source w)) u ∧
    x.tap 4+↑t=0 ∧ x.row u (x.tap 4)=(!value a v) ∧
    (∀ i<t, ¬detector.fires (run (code.row w) i) ∧ Tag.read (run (code.row w) i)=0) ∧
    Tag.sample (run (code.row w) t)=some (4,value a v) ∧
    (detector.fires (run (code.row w) t) ↔ goal.marked (CTS.next (source w))) := by
  intro w x u t
  obtain ⟨p,q,_,_,_⟩ := issued a v
  obtain ⟨g,h,e,f⟩ := found a v
  rw [placed]
  exact ⟨p,q,g,h,earlier a v,e,f.trans ((sender w).mark (p:=goal) q).symm⟩

theorem instant (a : Bool) (v : Word) (p : value a v=true) :
    marked (a::v) ∧ detector.eventually (code.row (a::v)) := by
  have b := (issued a v).2.2.2.2.mpr p
  have h := ((sender (a::v)).mark (p:=goal) (issued a v).2.1).mpr b
  exact ⟨⟨1,h⟩,⟨_,(firstGate a v).2.2.2.2.2.2.mpr h⟩⟩

private theorem absent {w : Word} (a : true∉w) : ¬marked w := by
  have f (s : CTS.Config prog) (i : Nat) (p : true∉s.tape) :
      ¬goal.marked (iterateSource CTS.next s i) := by
    induction i generalizing s with
    | zero => exact fun g => p (List.mem_of_mem_head? g.2)
    | succ i ih =>
      apply ih
      rw [CTS.next]
      split
      · exact p
      rename_i b v h
      simp [h] at p
      cases b <;> simp_all
  rintro ⟨i,g⟩
  exact f (source w) i a g

theorem verdict {w : Word} (h : w.length≤2) :
    (marked w ∧ detector.eventually (code.row w)) ∨
    (¬marked w ∧ ∀ t, ¬detector.fires (run (code.row w) t)) := by
  cases w with
  | nil =>
    exact .inr ⟨absent (by simp),fun t => by rw [placed];exact quiet (.inr (by decide)) t⟩
  | cons a v =>
    cases v with
    | nil =>
      cases a
      · exact .inr ⟨absent (by simp),fun t => by rw [placed];exact quiet (.inr (by decide)) t⟩
      exact .inl (instant true [] rfl)
    | cons b v =>
      have e : v=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h;omega)
      subst v
      cases b
      · cases a
        · exact .inr ⟨absent (by simp),fun t => by rw [placed];exact quiet (.inl (by decide)) t⟩
        have q := arrival10.2.1
        rw [row] at q
        exact .inl ⟨marked10,⟨7090,by rw [placed];exact q⟩⟩
      exact .inl (instant a [true] rfl)

theorem works (w : Word) (h : w.length≤2) :
    (detector.eventually (code.row w) ↔ Halts CTS.next goal.marked (source w)) ∧
    (detector.eventually (code.row w) ↔ ∃ k, (sender w).RawReport (Fast.shape prog) 1 k 0) := by
  have q : detector.eventually (code.row w) ↔ marked w := by
    rcases verdict h with ⟨p,g⟩|⟨p,g⟩
    · exact iff_of_true g p
    exact iff_of_false (fun ⟨t,e⟩ => g t e) p
  exact ⟨q,q.trans (observed w)⟩

theorem pairAlso :
    let w := [false,false,true]
    marked w ∧ detector.eventually (code.row w) ∧
      ∃ k, (sender w).RawReport (Fast.shape prog) 1 k 0 := by
  intro w
  have m : marked w := by
    refine ⟨3,?_⟩
    unfold w Plan.Target.marked
    decide +kernel
  exact ⟨m,⟨6326,by rw [placed];exact supplied.2.1⟩,(observed w).mp m⟩

theorem fails :
    let w := [false,false,false]
    ¬marked w ∧ detector.eventually (code.row w) := by
  intro w
  exact ⟨absent (by simp [w]),⟨1022,by rw [placed];exact extra.2⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
