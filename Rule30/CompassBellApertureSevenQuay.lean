import Rule30.CompassBellApertureSevenQuayEffect

namespace Rule30.Watched.Control.Seven.Edge.Quay
open Well (scanner)
open Harbor (detector out due)

theorem turns (m : Nat) (b : Bool) {n : Nat} (h : m<n) :
    out (row m b) (n+1)= !(out (row m b) n) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=m+1+k := ⟨n-(m+1),by omega⟩
  rw [Nat.add_assoc (m+1),due_late,due_late,Spring.expect]
  cases Spring.expect Spring.swap b Spring.unedited k <;> rfl

theorem isolated (m : Nat) (b : Bool) (base span : Nat) :
    let y := iterateSource CTS.next (source m b)
    ∃ i,base≤i ∧ (scanner machine).Mark (y i) ∧
      ∀ j,i<j → j≤i+span → ¬(scanner machine).Mark (y j) := by
  obtain ⟨j,h,lag,_,t,q,_⟩ := station m b
  rw [encoded] at t
  have l (n : Nat) : n≤j n := by
    induction n with
    | zero => omega
    | succ n ih => have := h n (n+1) (by omega);omega
  obtain ⟨n,v,k⟩ : ∃ n,base+span≤n ∧ out (row m b) n=true := by
    cases e : out (row m b) (base+span+m+1) with
    | true => exact ⟨_,by omega,e⟩
    | false => exact ⟨base+span+m+1+1,by omega,by rw [turns m b (by omega),e];rfl⟩
  refine ⟨j n,by have := l n;omega,(t n).2.mark.mpr k,?_⟩
  intro i a p u
  obtain ⟨o,rfl,_⟩ := (q i).mp u
  have f : n<o := by
    rcases Nat.lt_trichotomy n o with e|e|e
    · exact e
    · subst o;omega
    have := h _ _ e;omega
  have d : j (n+1)≤j o := by
    by_cases e : n+1=o
    · rw [e];omega
    exact Nat.le_of_lt (h _ _ (by omega))
  have u := Nat.lt_two_pow_self (n:=15*(n+1))
  have := lag n
  omega

theorem aperiodic (m : Nat) (b : Bool) :
    let y := iterateSource CTS.next (source m b)
    ¬∃ k p : Nat,0<p ∧ ∀ i≥k,(scanner machine).Mark (y i) ↔ (scanner machine).Mark (y (i+p)) := by
  dsimp only
  rintro ⟨k,p,u,w⟩
  obtain ⟨i,l,h,z⟩ := isolated m b k p
  exact z (i+p) (by omega) (Nat.le_refl _) ((w i l).mp h)

end Rule30.Watched.Control.Seven.Edge.Quay
