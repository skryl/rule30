import Rule30.CompassBellApertureSevenQuayStart

namespace Rule30.Watched.Control.Seven.Edge.Quay
open Harbor (block readAt detector observed out due)
open Spring (Controls unedited)

def Untouched (m : Nat) (v : Controls) := ∀ k≤m,v k=false

variable {m : Nat} {v : Controls}

theorem Untouched.prefix (h : Untouched m v) (s : Row) {k : Nat} (u : k≤m+1) :
    block s v k=run s (15*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [block,Spring.replace,h _ (by omega),if_neg (by decide),ih (by omega),
      ←run_add,←run_add,show 15*k+13+2=15*(k+1) by omega]

theorem Untouched.active (h : Untouched m v) (b : Bool) {k : Nat} (u : m<k) :
    ∃ a,Harbor.Ready (block (row m b) v k) a := by
  obtain ⟨i,rfl⟩ : ∃ i,k=m+1+i := ⟨k-(m+1),by omega⟩
  induction i with
  | zero =>
    rw [Nat.add_zero,h.prefix _ (by omega)]
    exact ⟨b,(awake _ _).1⟩
  | succ i ih =>
    obtain ⟨a,d⟩ := ih (by omega)
    rw [←Nat.add_assoc,block]
    exact ⟨_,(d.visit _).2.2⟩

theorem Untouched.before (h : Untouched m v) (b : Bool) {k : Nat} (u : k≤m) :
    observed (row m b) v k=false := by
  rw [observed,Harbor.probe,h.prefix _ (by omega),←run_add]
  exact (early m b (i:=15*k+13) (by omega)).2 (by omega)

theorem flight (h : Untouched m v) (b : Bool) :
    Flight (controller m b) (row m b) v := by
  intro n j u
  by_cases f : n≤m
  · have k : readAt (block (row m b) v n) (v n) j=run (row m b) (15*n+j) := by
      rw [readAt,h.prefix _ (by omega),h _ f,Spring.replace,if_neg (show ¬false=true by decide),
        run_add]
      split
      · subst j;rfl
      rfl
    dsimp only
    rw [k,h.before b f]
    exact ⟨(early m b (i:=15*n+j) (by omega)).1,
      iff_of_false ((awake m b).2 _ (by omega)) (by simp)⟩
  obtain ⟨a,d⟩ := h.active b (Nat.lt_of_not_ge f)
  have e := d.visit (v n)
  refine ⟨(readyPulse d _ u).trans ?_,?_⟩
  · simp [controller,pulses,lead,show ¬15*n+j<15*m+6 by omega,show 15*n+j≠15*m+6 by omega,
      show ¬15*n+j<15*(m+1) by omega,Harbor.clock,show (15*n+j)%15=j%15 by omega]
  rw [observed,e.1]
  exact e.2.1 j u

theorem ordinary (m : Nat) (b : Bool) :
    Flight (controller m b) (row m b) unedited :=
  flight (fun _ _ => rfl) b

theorem due_early (m : Nat) (b : Bool) {k : Nat} (u : k≤m) : out (row m b) k=false :=
  (early m b (i:=15*k+13) (by omega)).2 (by omega)

theorem due_late (m : Nat) (b : Bool) (k : Nat) :
    out (row m b) (m+1+k)=Spring.expect Spring.swap b unedited k := by
  rw [out,due,show 15*(m+1+k)+13=15*(m+1)+due k by unfold due;omega,run_add]
  exact (awake m b).1.output k

end Rule30.Watched.Control.Seven.Edge.Quay
