import Rule30.QueueDialGlintBank

/-! Check the marked rays in order. Only if all agree, scan the new
sites beyond the last mark until the next difference appears.
No site is reached twice by the extension part of this search. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def beyond (x : Row) (t z : Nat) := ∀r,bank x r t=true → r<z

def pick (x : Row) (t z : Nat) :=
  change x t z=true ∧
   (bank x z t=true ∧ (∀r<z,bank x r t=true → change x t r≠true) ∨
     beyond x t z ∧ (∀r,bank x r t=true → change x t r≠true) ∧
     (∀r<z,beyond x t r → change x t r≠true))

theorem unique (x : Row) (t z y : Nat) (p : pick x t z) (q : pick x t y) : z=y := by
  rcases p with ⟨g,⟨a,b⟩|⟨a,b,c⟩⟩ <;> rcases q with ⟨h,⟨d,e⟩|⟨d,e,f⟩⟩
  · exact Nat.le_antisymm (Nat.le_of_not_gt fun l => b _ l d h)
      (Nat.le_of_not_gt fun l => e _ l a g)
  · exact False.elim (e _ a g)
  · exact False.elim (b _ d h)
  exact Nat.le_antisymm (Nat.le_of_not_gt fun l => c _ l d h)
    (Nat.le_of_not_gt fun l => f _ l a g)

variable (w : Word)

theorem selected (t i k : Nat) (g : t=2^i*(2*k+1)) :
    pick (seed w) t (depth w i) := by
  obtain ⟨h,l⟩ := (first ..).mp ((detects w t i k g _).mpr rfl)
  refine ⟨h,?_⟩
  by_cases f : 2^i<t
  · exact .inl ⟨(listed ..).mpr f,fun r e _ => l r e⟩
  have b : beyond (seed w) t (depth w i) := by
    intro r e
    obtain ⟨j,p,rfl⟩ := (positions ..).mp e
    exact Anchor.ordered w (Nat.lt_of_not_ge fun m =>
      f (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) m) p))
  exact .inr ⟨b,fun r e => l r (b r e),fun r e _ => l r e⟩

theorem sparse (t z : Nat) (p : 0<t) :
    pick (seed w) t z ↔ flash (seed w) t z=true := by
  obtain ⟨i,k,g⟩ := Ruler.decompose t p
  rw [detects w t i k g]
  exact ⟨fun e => unique _ _ _ _ e (selected w t i k g),fun e => e.symm ▸ selected w t i k g⟩

theorem update (t z r : Nat) (h : pick (seed w) t z) :
    bank (seed w) r (t+1)=true ↔ bank (seed w) r t=true ∨ r=z := by
  have l : 0<t := by
    cases t with
    | zero => have f := h.1;simp [change] at f
    | succ => omega
  rw [bank,Bool.or_eq_true,←sparse w t r l]
  exact or_congr_right ⟨fun e => unique _ _ _ _ e h,fun e => e.symm ▸ h⟩

theorem onePass (s t z r : Nat) (l : s<t) (g : pick (seed w) s z)
    (f : beyond (seed w) t r) : z<r := by
  have e := (update w s z z g).mpr (.inr rfl)
  obtain ⟨i,y,rfl⟩ := (positions ..).mp e
  exact f _ ((listed ..).mpr (by omega))

theorem signal (t i k : Nat) (g : t=2^i*(2*k+1)) :
    read (seed w) t (depth w i)=Orbit.answer (Orbit.packet root t) := by
  have e : 2^i≤t := by rw [g];exact Nat.le_mul_of_pos_right _ (by omega)
  have h : (!bank (seed w) (depth w i) t)=decide (k=0) := by
    rw [Bool.eq_iff_iff,(show ∀b : Bool,(!b)=true ↔ b≠true by decide),
      ne_eq,listed,decide_eq_true_eq]
    cases k with
    | zero => simp [g]
    | succ k =>
      have := Nat.mul_lt_mul_of_pos_left (show 1<2*(k+1)+1 by omega) (Nat.two_pow_pos i)
      rw [Nat.mul_one] at this;omega
  rw [read,h,counts,Anchor.numbered w t i e,Orbit.packets t i k g]

theorem decoded (n : Nat) (v : Word) (z : Nat)
    (g : pick (seed w) (release (3*n) v) z) :
    read (seed w) (release (3*n) v) z=v.head? := by
  have e : 0<release (3*n) v := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  obtain ⟨i,k,y⟩ := Ruler.decompose _ e
  rw [unique _ _ _ _ g (selected w _ i k y),signal w _ i k y,Orbit.decode]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
