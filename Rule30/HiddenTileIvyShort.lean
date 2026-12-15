import Rule30.HiddenTileIvyPeak

/-! From the short packet the trajectory becomes empty at
the first zero height. Erasing one actual double write selects
this same alternative, from the phase following that write. -/
namespace Rule30.HiddenTile.Ivy.Count
open Twig (state reset Strike)
open CTS (Program)
open Fifo (table line)
open Willow (Slot)

variable {x : Row} {p : Program} {h : Nat → Nat} {n k d j : Nat}

theorem twoOrZero (p : Program) (n k : Nat) :
    state (maps p) n 2 k=2 ∨ state (maps p) n 2 k=0 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [state]
    rcases ih with z|z
    · rw [z,maps.live];split <;> simp
    exact Or.inr (by rw [z];rfl)

theorem Profile.short (s : Profile p h) (a : 0<h n) (u : Nat) :
    state (maps p) n 2 u=0 ↔ ∃r,n≤r ∧ r≤n+u ∧ h r=0 := by
  induction u with
  | zero =>
    refine iff_of_false (by rw [state];decide) ?_
    rintro ⟨r,l,b,z⟩
    rw [show r=n by omega] at z
    omega
  | succ u ih =>
    rw [state]
    rcases twoOrZero p n u with q|q
    · have b : ¬∃r,n≤r ∧ r≤n+u ∧ h r=0 := by
        rw [←ih,q]
        decide
      rw [q,maps.live]
      constructor
      · intro f
        refine ⟨n+u+1,by omega,by omega,(s.boundary _).mp ?_⟩
        split at f
        · assumption
        contradiction
      rintro ⟨r,l,c,z⟩
      have e : r=n+u+1 := by
        apply Decidable.byContradiction
        intro y
        exact b ⟨r,l,by omega,z⟩
      rw [e] at z
      rw [if_pos ((s.boundary _).mpr z)]
    obtain ⟨r,l,b,z⟩ := ih.mp q
    rw [q]
    exact iff_of_true rfl ⟨r,l,by omega,z⟩

theorem Profile.exhausted (s : Profile p h) (k : Nat) :
    line p [true] k=[] ↔ ∃r,r≤k ∧ h r=0 := by
  have a : allowed 1 2 := Or.inr (Or.inr ⟨rfl,by decide⟩)
  change line p (tape 1 2) k=[] ↔ _
  rw [s.zero a,s.short (by rw [s.first];decide)]
  simp

theorem Loaded.erasure (g : Loaded x p 3) (s : Profile p h) (v : Strike d j)
    (b : table p k=[true,true]) (t : Nat) :
    emptyAt (veto x k d j) 0 t ↔
      ∃q,t=anchor q+65 ∧ ∃r,k<r ∧ r≤q ∧ h r=0 := by
  have l : 0<h (k+1) := by
    rcases s.balance k with e|e
    · omega
    rw [b] at e
    simp at e
  have z (u : Nat) : Fifo.revised p [true,true,true] k u=[] ↔
      ∃r,k+1≤r ∧ r≤k+1+u ∧ h r=0 := by
    obtain ⟨a,e⟩ := revisedTape s k u
    rw [←e,tape.empty a,updated.after,reset,constantFull,Nat.zero_add]
    change state (maps p) (k+1) (maps p k 1) u=0 ↔ _
    rw [maps.drop,b,if_neg (by decide),s.short l]
  simp only [g.stops s v k,z]
  constructor
  · rintro ⟨u,e,a⟩
    exact ⟨_,e,a⟩
  rintro ⟨q,e,r,b,c,y⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤q by omega)
  exact ⟨u,e,r,b,c,y⟩

end Rule30.HiddenTile.Ivy.Count
