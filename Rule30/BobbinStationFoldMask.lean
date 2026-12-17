import Rule30.BobbinStationFoldChange

/-!
At a record with no earlier positive bit, its one-site change toggles
the actual observer. The precise first-report delay follows for any
zero in the initial run of zeros.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Flight (span site)
open Array (read moment store address instant Earliest)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000

variable (m n k r : Nat) (s : List Bool) (p q : Bool) (mask : Nat → Bool)
variable {i : Nat}

theorem ordinaryTest (lt : i<s.length) :
    detector.fires (run (input m n s p q) (Array.check m n i)) ↔
      state (p && q) (s.take i)=false ∧ s[i]=true := by
  rw [input,Array.check,run_add,Flight.arrival (blank _ _ _)]
  have h := atIndex s p q lt
  rw [cell,Stream.wire,Stream.wire,Bool.false_or] at h
  exact test h

theorem repeated (bound : Array.depth s≤m) (lt : k<r) (a : Earliest s mask i) :
    let y := Array.sample m n r i (compare m n k s p q mask)
    detector.fires y ↔ state (p && q) (s.take i)=false ∧ s[i]'a.1=false := by
  let y := Array.sample m n r i (compare m n k s p q mask)
  have h := shiftedRecord m n k r s p q mask bound lt a 0
  simp only [Nat.add_zero,show (-272:Int)+↑(0:Nat)= -272 by decide] at h
  have z : y (-272)=s[i]'a.1 := (rerouted m n k r s p q mask bound lt a).1
  have e (j : Int) (lo : -271≤j) : y j=run (row s p q) (read i) j :=
    (h.2 j (by omega)).symm.trans (seen m n r s p q bound _ _ (by have := Array.times s a.1;omega))
  have g := atIndex s p q a.1
  rw [cell,Stream.wire] at g
  change detector.fires y ↔ _
  rw [fires]
  constructor
  · intro w
    have d := w 6 (by decide) (by decide)
    rw [e _ (by decide),g.data] at d
    have u : (!(state (p && q) (s.take i)))=true := d
    exact ⟨by simpa using u,z.symm.trans (w _ (by decide) (by decide))⟩
  rintro ⟨c,b⟩ j lo up
  by_cases q : j= -272
  · rw [q,z,b];rfl
  rw [c] at g
  exact (e _ (by omega)).trans (base g _ (by omega) up)

theorem redirected (bound : Array.depth s≤m) (lt : k<n) (a : Earliest s mask i) :
    let y := compare m n k s p q mask
    (∀ t<Array.check m n i, detector.fires (y t) ↔ detector.fires (run (input m n s p q) t)) ∧
    (detector.fires (y (Array.check m n i)) ↔ state (p && q) (s.take i)=false ∧ s[i]'a.1=false) := by
  have h := repeated m n k n s p q mask bound lt a
  have e (f : Nat → Row) : Array.sample m n n i f=f (Array.check m n i) := by
    funext j
    simp [Array.sample,site]
  dsimp only at h
  rw [e] at h
  exact ⟨before m n k s p q (Array.difference m n k s (image m n k s p q) mask a),h⟩

private theorem quiet {b : Bool} (clear : state b (s.take i)=false)
    {t : Nat} (lt : t<moment i) : ¬active s b t := by
  induction i generalizing s t b with
  | zero => simp [moment] at lt
  | succ i ih =>
    cases s with
    | nil => simp [active]
    | cons d s =>
      rw [List.take_succ_cons,shift] at clear
      rw [shifted]
      rintro (f|⟨_,z⟩)
      · have u : (b || d)=false := (Bool.or_eq_false_iff.mp clear).1
        cases b <;> cases d <;> simp_all [flag]
      exact ih s clear (by unfold moment at *;omega) z

theorem noneBefore (bound : Array.depth s≤m) (clear : state (p && q) (s.take i)=false)
    (t : Nat) (lt : t<Array.check m n i) : ¬detector.fires (run (input m n s p q) t) := by
  rw [stationary m n s p q bound t,hit]
  rintro ⟨_,(⟨_,z⟩|⟨_,h⟩)⟩
  · simp [state,z] at clear
  exact quiet s clear (by unfold Array.check Array.read at lt;omega) h

theorem firstReport (bound : Array.depth s≤m) (lt : k<n) (a : Earliest s mask i)
    (clear : state (p && q) (s.take i)=false) (off : s[i]'a.1=false) :
    let f := compare m n k s p q mask
    detector.fires (f (Array.check m n i)) ∧ ∀ t<Array.check m n i, ¬detector.fires (f t) := by
  have h := redirected m n k s p q mask bound lt a
  exact ⟨h.2.mpr ⟨clear,off⟩,fun t l e =>
    noneBefore m n s p q bound clear _ l ((h.1 t l).mp e)⟩

theorem silent (len : Nat) (bound : Array.depth (List.replicate len false)≤m) (t : Nat) :
    ¬detector.fires (run (input m n (List.replicate len false) false false) t) := by
  intro z
  have h := (Source.hitIff _ false false).mp ⟨_,((stationary m n _ _ _ bound t).mp z).2⟩
  simp [Array.Source.answer,List.contains_iff_mem] at h

end Rule30.Quad.Command.BobbinStation.Bank.Fold
