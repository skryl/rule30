import Rule30.DoubleLiveRouteRead

/-!
Editing site 1 at phase 58 implements a one-bead change of the first
raw train. This is an equality of entire rows at phase 58 and therefore
of the whole infinite future. Earlier alarms are discussed separately
when applying the result to a particular program.
-/
namespace Rule30.Double.Live.Route

/-- A write affects exactly one physical site. -/
def write (z : Row) (v : Bool) : Row :=
  fun i => if i=1 then v else z i

variable {z w : Row} {b c d : Train}

/-- Phase 58 reads the raw first bead, one tick before comparison. -/
theorem first (h : Fits z b c) (n : Nat) : run z (64*n+58) 1=b n := by
  change (run z (64*n+57) 0 ^^ (run z (64*n+57) 1 || run z (64*n+57) 2))=b n
  rw [(h.heads n).1,(h.heads n).2.1,Bool.or_true]
  cases b n <;> rfl

private theorem same_level {n : Nat} (g : ∀ k, k≠n → b k=d k)
    (t : Nat) (l : t≠64*n+57) : level b c t=level d c t := by
  unfold level
  split
  · rw [g _ (by omega)]
  rfl

/-- A single edit realizes the *whole state* of an alternative input,
not just the value of a detector. Any common right exterior is allowed. -/
theorem write_eq (h : Fits z b c) (f : Fits w d c)
    (r : ∀ i>0, z i=w i) {n : Nat} (g : ∀ k, k≠n → b k=d k) :
    write (run z (64*n+58)) (d n)=run w (64*n+58) := by
  have past (t : Nat) (l : t≤64*n+57) : ∀ i>0, run z t i=run w t i := by
    induction t with
    | zero => exact r
    | succ t ih =>
      have e (i : Int) (p : i≥0) : run z t i=run w t i := by
        by_cases a : i=0
        · subst i
          rw [h.emit,f.emit,same_level g t (by omega)]
        exact ih (by omega) i (by omega)
      intro i a
      rw [run,run,step,step,e _ (by omega),e _ (by omega),e _ (by omega)]
  funext i
  rw [write]
  split
  · subst i
    exact (first f n).symm
  by_cases a : 0<i
  · have u := past _ (Nat.le_refl _)
    change step (run z (64*n+57)) i=step (run w (64*n+57)) i
    rw [step,step,
      u _ (by omega),u _ (by omega),u _ (by omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -↑j := ⟨(-i).toNat,by omega⟩
  rw [h.west_at,f.west_at]
  exact west_congr _ _ _ _ _ (fun k _ => same_level g _ (by omega))

/-- The second cell records the selected value, with inverted polarity. -/
theorem written (h : Fits z b c) (n : Nat) (v : Bool) :
    run (write (run z (64*n+58)) v) 1 2=(!v) := by
  let d : Train := fun k => if k=n then v else b k
  let w : Row := fun i => if i≤0 then seed d c 0 i else z i
  have f : Fits w d c := by
    intro i
    rw [show w (-↑i)=seed d c 0 (-↑i) by simp [w]]
    exact fits_seed _ _ _ i
  have s : ∀ i>0, z i=w i := by intro i l;simp [w,(show ¬ i≤0 by omega)]
  have g : ∀ k, k≠n → b k=d k := by intro k l;simp [d,l]
  rw [show write (run z (64*n+58)) v=run w (64*n+58) by
    simpa only [d,if_true] using write_eq h f s g,← run_add]
  exact (f.heads n).2.2.2.2.trans (by simp [d])

end Rule30.Double.Live.Route
