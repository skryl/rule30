import Rule30.QuickLibrarySteerStandbyTapBoundRanks
import Rule30.QuickLibrarySteerStandbyTapBoundSound

namespace Rule30.Quick.Seven.Library.Steer.Standby.Tap.Bound
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! If 34 visits pass quietly, the receiver has entered
a region insensitive to the entire tail from site 10 east. -/

def budget (x : Row) := rank (cert 0) x 0

variable {x : Row} {n : Nat}

private theorem lowThree : ∀z : Fin 1024,z.val.testBit 0=true →
    z.val.testBit 1=false → z.val.testBit 2=true → z.val%8=5 := by
  decide +kernel

theorem classify (h : Head x) (q : x 2=true) :
    Board x true ∨ (0<budget x ∧ budget x<595) := by
  let z := pack (fun i => x (0+↑i)) 10
  have l : z<1024 := pack_lt _ 10
  have a : Has x 0 10 z := fun i e => by simp [z,pack_bit,e]
  have r : z%8=5 := lowThree ⟨z,l⟩ ((a 0 (by decide)).trans h.zero)
    ((a 1 (by decide)).trans h.one) ((a 2 (by decide)).trans q)
  by_cases eq : z=0x3ad
  · rw [eq] at a
    exact Or.inl ⟨h.west,a⟩
  have e := starts ⟨z,l⟩
  simp only [initial,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  have v := e.resolve_left (by simp [r,eq])
  right
  unfold budget
  rw [walk _ _ _ a]
  exact ⟨low v.1 _ _,high v.2 _ _⟩

theorem spend (h : Head x) (q : x 2=true) (p : 0<budget x) (l : budget x<595) :
    budget (run x 18)+18≤budget x := by
  have e (t : Nat) (a : t≤18) : rank (cert (t%18)) (run x t) 0+t≤budget x := by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih =>
      have m := ih (by omega)
      have r : 0<rank (cert (t%18)) (run x t) 0 := by
        rw [Nat.mod_eq_of_lt (by omega : t<18)]
        cases t with
        | zero => exact p
        | succ t => exact low (positivePhase ⟨t,by omega⟩) _ _
      have b : run x t (-1)=drive t := (h.visit q t (by omega)).west 0
      have d := falls ⟨t,by omega⟩
      dsimp only at d
      rw [←b] at d
      rw [Nat.mod_eq_of_lt (by omega : t<18)] at r m
      have g := drop _ d r (by omega)
      rw [run]
      omega
  exact e 18 (by decide)

theorem again (a : Board x true) : Board (run x 18) true := by
  rw [←frame_zero]
  exact a.next 0

theorem credit (h : Head x) (g : good x (n+1)) :
    Board (run x (18*n)) true ∨
      (0<budget (run x (18*n)) ∧ budget (run x (18*n))+18*n<595) := by
  induction n with
  | zero => exact classify h (g 0 (by decide))
  | succ n ih =>
    have f : good x (n+1) := fun k l => g k (by omega)
    have a := h.revisit f
    have u := classify a (g _ (by omega))
    rw [Nat.mul_succ,run_add] at u ⊢
    rcases u with u|u
    · exact Or.inl u
    rcases ih f with b|b
    · exact Or.inl (again b)
    have e := spend (h.revisit (n:=n) (fun k l => f k (by omega)))
      (f n (by omega)) b.1 (by omega)
    exact Or.inr ⟨u.1,by omega⟩

theorem locked (h : Head x) (g : good x 34) : Board (run x 594) true := by
  rcases credit (n:=33) h g with b|b
  · exact b
  omega

theorem quiet (h : Head x) (g : good x 34) (n : Nat) : run x (18*n) 2=true := by
  by_cases l : n<34
  · exact g n l
  have a (j : Nat) : Board (run x (594+18*j)) true := by
    induction j with
    | zero => exact locked h g
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,run_add]
      exact again ih
  rw [show 18*n=594+18*(n-33) by omega]
  exact ((a _).label 2 (by decide)).symm

theorem finite (h : Head x) :
    (∃t,triple x t) ↔ ∃n<34,run x (18*n) 2=false := by
  rw [h.alarm]
  constructor
  · rintro ⟨n,q⟩
    apply Classical.byContradiction
    intro no
    have g : good x 34 := by
      intro k l
      cases b : run x (18*k) 2
      · exact False.elim (no ⟨k,l,b⟩)
      rfl
    rw [quiet h g] at q
    contradiction
  rintro ⟨n,_,q⟩
  exact ⟨n,q⟩

end Rule30.Quick.Seven.Library.Steer.Standby.Tap.Bound
