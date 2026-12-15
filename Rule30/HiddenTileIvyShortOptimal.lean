import Rule30.HiddenTileIvyShortHands

/-! At one fixed site, three samples are necessary even for this single orbit. -/
namespace Rule30.HiddenTile.Ivy.Short
open Willow (Slot older)
open Twig (rhythm state)
open Rotor.Front.Pair.Compass (bit)

variable {x : Row} {i : Slot} {t u q k d : Nat}

def Mark (x : Row) (early late t : Nat) :=
  ∃k,t+early=period*k+late ∧ occupied x k

variable {early late n : Nat}

theorem Mark.pattern (g : Ready x rhythm start) (h : Mark x early late t) :
    ∃k,t+early=194945*k+late ∧ k%3≠2 := by
  obtain ⟨j,e,v⟩ := h
  rw [g.read,start,Twig.pattern,decide_eq_true_eq] at v
  exact ⟨_,e,v⟩

theorem positive (g : Ready x rhythm start) (early late n : Nat) :
    ∃t,n≤t ∧ Mark x early late t := by
  let k := 3*(n+early)
  refine ⟨period*k+late-early,by unfold period k;omega,k,by unfold period k;omega,?_⟩
  rw [g.read,start,Twig.pattern,decide_eq_true_eq]
  unfold k
  omega

theorem Mark.gap (g : Ready x rhythm start) (h : Mark x early late t)
    (v : Mark x early late (t+period)) (p : Mark x early late (t+2*period)) : False := by
  obtain ⟨_,_,_⟩ := h.pattern g
  obtain ⟨_,_,_⟩ := v.pattern g
  obtain ⟨_,_,_⟩ := p.pattern g
  unfold period at *
  omega


theorem noTwo (g : Ready x rhythm start) (d n early late : Nat)
    (test : Bool → Bool → Prop) :
    ¬∀t,n≤t → (test (run x t 0) (run x (t+d) 0) ↔ Mark x early late t) := by
  intro h
  obtain ⟨t,l,v⟩ := positive g early late n
  have m := (h t l).mpr v
  have acceptsPair {u : Nat} (z : Occurs x d (run x t 0) (run x (t+d) 0) n u) :
      Mark x early late u := (h u z.1).mp (by rwa [z.2.1,z.2.2])
  rcases alternatives g d n t with ⟨w,p⟩ | ⟨i,j,r,s,a⟩
  · have b (k : Nat) (q : n≤k) : Mark x early late (period*k+w) :=
      acceptsPair ⟨by unfold period;omega,p k⟩
    apply Mark.gap g (b n (Nat.le_refl _))
    · rw [show period*n+w+period=period*(n+1)+w by unfold period;omega]
      exact b _ (by omega)
    rw [show period*n+w+2*period=period*(n+2)+w by unfold period;omega]
    exact b _ (by omega)
  obtain ⟨_,e,_⟩ := (acceptsPair r).pattern g
  obtain ⟨_,f,_⟩ := (acceptsPair s).pattern g
  unfold period at a
  omega


theorem optimal :
    ∃e : Encoding,
      (∀w t,three (run (e.row w)) t ↔ Mark (e.row w) 0 24483 t) ∧
      ∀d n early late (test : Bool → Bool → Prop),
        ¬∀t,n≤t → (test (run (e.row [true,false]) t 0)
          (run (e.row [true,false]) (t+d) 0) ↔ Mark (e.row [true,false]) early late t) := by
  obtain ⟨e,g,a⟩ := threeProgram
  exact ⟨e,a,noTwo (g [true,false])⟩

end Rule30.HiddenTile.Ivy.Short
