import Rule30.CompassBellApertureSevenHarborEncoding

/-!
The two clocks have different speeds. The ordinary detector times
and source mark times correspond in both directions, in order.
-/
namespace Rule30.Watched.Control.Seven.Edge.Harbor
open Spring (swap)
open Well (setup scanner Fires)

theorem stationary (w : List Bool) :
    let b := w.head?.getD false
    let σ := setup swap
    let y := iterateSource CTS.next (Well.initial σ b)
    let s := code.row w
    let t k := w.length+9+due k
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(560*(n+1))<j (n+1)) ∧
      (∀ n,(Well.tape σ b).length≤j n ∧ Fires σ (run s (t n) 3) (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ detector.fires (run s (t n))) ∧
      (∀ u,detector.fires (run s u) ↔ ∃ n,u=t n ∧ (scanner σ).Mark (y (j n))) := by
  dsimp only
  rw [encoded]
  obtain ⟨q,r⟩ := delayed w.length (w.head?.getD false)
  obtain ⟨j,h,g,a,m,p⟩ := q.ordinary
  refine ⟨j,h,g,?_,?_,?_⟩
  · intro n;rw [run_add];exact a n
  · intro i
    rw [m]
    apply exists_congr
    intro n
    rw [←run_add]
  intro u
  by_cases l : u<w.length+9
  · exact iff_of_false (r u l) (by rintro ⟨n,e,_⟩;omega)
  have d := p (u-(w.length+9))
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt l)] at d
  rw [d]
  apply exists_congr
  intro n
  exact and_congr (by omega) Iff.rfl

end Rule30.Watched.Control.Seven.Edge.Harbor
