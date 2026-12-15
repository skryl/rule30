import Rule30.CompassBellApertureSevenWellSync

/-!
Both choices recur in the plain source. The binary mark times
have unbounded intervening gaps even though the sampled bit
merely alternates with the period number.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Spring (swap out)

theorem isolated (b : Bool) (base span : Nat) :
    let σ := setup swap
    let y := iterateSource CTS.next (initial σ b)
    ∃ i,base≤i ∧ (scanner σ).Mark (y i) ∧
      ∀ j,i<j → j≤i+span → ¬(scanner σ).Mark (y j) := by
  let s := Spring.initial swap b
  obtain ⟨j,h,lag,t,q⟩ := marks swap b
  have l (n : Nat) : n≤j n := by
    induction n with
    | zero => omega
    | succ n ih => have := h n (n+1) (by omega);omega
  obtain ⟨n,v,k⟩ : ∃ n,base+span≤n ∧ out s n=true := by
    cases e : out s (base+span) with
    | true => exact ⟨_,Nat.le_refl _,e⟩
    | false => exact ⟨base+span+1,by omega,by rw [Spring.oscillation,e];rfl⟩
  refine ⟨j n,by have := l n;omega,(q _).mpr ⟨n,rfl,k⟩,?_⟩
  intro i a p u
  obtain ⟨m,rfl,_⟩ := (q i).mp u
  have f : n<m := by
    rcases Nat.lt_trichotomy n m with e|e|e
    · exact e
    · subst m;omega
    have := h _ _ e;omega
  have d : j (n+1)≤j m := by
    by_cases e : n+1=m
    · rw [e];omega
    exact Nat.le_of_lt (h _ _ (by omega))
  have u := Nat.lt_two_pow_self (n:=560*(n+1))
  have := lag n
  omega

theorem aperiodic (b : Bool) :
    let σ := setup swap
    let y := iterateSource CTS.next (initial σ b)
    ¬∃ k p : Nat,0<p ∧ ∀ i≥k,(scanner σ).Mark (y i) ↔ (scanner σ).Mark (y (i+p)) := by
  dsimp only
  rintro ⟨k,p,u,w⟩
  obtain ⟨i,l,h,z⟩ := isolated b k p
  exact z (i+p) (by omega) (Nat.le_refl _) ((w i l).mp h)

end Rule30.Watched.Control.Seven.Edge.Well
