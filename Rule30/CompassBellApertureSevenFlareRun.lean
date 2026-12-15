import Rule30.CompassBellApertureSevenFlareGate

namespace Rule30.Watched.Control.Seven.Edge.Flare
open Harbor (detector block readAt observed out)
open Fuse (preload)
open Quay (Untouched Flight)
open Spring (Controls unedited)

variable {m : Nat} {v : Controls}

theorem active (h : Untouched m v) {k : Nat} (u : m<k) :
    ∃ a,Harbor.Ready (block (preload m true) v k) a := by
  obtain ⟨i,rfl⟩ : ∃ i,k=m+1+i := ⟨k-(m+1),by omega⟩
  induction i with
  | zero =>
    rw [Nat.add_zero,h.prefix _ (by omega)]
    exact ⟨true,ready _⟩
  | succ i ih =>
    obtain ⟨a,d⟩ := ih (by omega)
    rw [←Nat.add_assoc,block]
    exact ⟨_,(d.visit _).2.2⟩

theorem normal {s : Row} {n j : Nat} (u : ∀ k≤n,v k=false) :
    readAt (block s v n) (v n) j=run s (15*n+j) := by
  have h : Untouched n v := u
  rw [readAt,h.prefix _ (by omega),h _ (Nat.le_refl n),Spring.replace,
    if_neg (show ¬false=true by decide),run_add]
  split
  · subst j;rfl
  rfl

theorem edited (h : Untouched m v) : Flight (track m true) (preload m true) v := by
  intro n j u
  by_cases l : n≤m
  · have p := early m true (j:=15*n+j) (by omega)
    dsimp only
    rw [normal (fun k z => h _ (by omega)),observed,Harbor.probe,h.prefix _ (by omega),←run_add,
      (early m true (j:=15*n+13) (by omega)).2.1 (by omega)]
    exact ⟨p.1,iff_of_false p.2.2 (by simp)⟩
  obtain ⟨a,d⟩ := active h (Nat.lt_of_not_ge l)
  have e := d.visit (v n)
  refine ⟨(Quay.readyPulse d _ u).trans ?_,?_⟩
  · simp [track,Fuse.due,show 15*m+11≤15*n+j by omega,
      Harbor.clock,show (15*n+j)%15=j%15 by omega]
  rw [observed,e.1]
  exact e.2.1 j u

theorem ordinary (m : Nat) (b : Bool) : Flight (track m b) (preload m b) unedited := by
  cases b
  · rw [Fuse.original]
    intro n j _
    dsimp only
    rw [normal (v:=unedited) (fun _ _ => rfl),observed,Harbor.probe,Harbor.normal,←run_add,
      (dormant (15*n+13)).2.1 (by omega)]
    exact ⟨(dormant _).1,iff_of_false (dormant _).2.2 (by simp)⟩
  exact edited (fun _ _ => rfl)

theorem firstBits (m : Nat) (b : Bool) {n : Nat} (h : n≤m) :
    out (preload m b) n=false :=
  (early m b (j:=15*n+13) (by omega)).2.1 (by omega)

theorem unmarked (m n : Nat) : out (preload m false) n=false := by
  rw [Fuse.original]
  exact (dormant (15*n+13)).2.1 (by omega)

theorem marked (m k : Nat) :
    out (preload m true) (m+1+k)=true ↔ ∃ i,k=2*i := by
  rw [out,Harbor.due,show 15*(m+1+k)+13=15*(m+1)+Harbor.due k by unfold Harbor.due;omega,
    run_add,←out,(ready m).output,Spark.phaseTrue]

end Rule30.Watched.Control.Seven.Edge.Flare
