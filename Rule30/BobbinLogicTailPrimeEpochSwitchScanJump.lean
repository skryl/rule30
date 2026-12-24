import Rule30.Clock

/-! In the frame moving west, a period doubling forces the preceding
bit to be zero. The next bit then settles high, and the one after it
becomes a delayed complement of the doubling bit. -/

namespace Rule30.WriteChain.Scan.West

open Carrier (ray advance)
open Clock (Returns)

set_option maxHeartbeats 5000000

variable {x : Row} {i : Int} {s p t : Nat}

def Flips (x : Row) (i : Int) (s p : Nat) :=
  ∀t, s≤t → ray x (t+p) i= !ray x t i

def Low (x : Row) (i : Int) (s : Nat) :=
  ∀t, s≤t → ray x t i=false

def High (x : Row) (i : Int) (s : Nat) :=
  ∀t, s≤t → ray x t i=true

structure Jump (x : Row) (i : Int) (s p : Nat) : Prop where
  prior : Returns x (i-1) s p
  full : Returns x i s (p+p)
  flip : Flips x i s p

theorem Flips.variable (h : Flips x i s p) (t : Nat) : ¬ Low x i t := by
  intro z
  have a := h (s+t) (by omega)
  rw [z _ (by omega),z _ (by omega)] at a
  contradiction

theorem alternatives (h : Returns x i s p) (hp : 0<p) :
    Returns x (i+1) (s+p) p ∨ Jump x (i+1) s p := by
  by_cases e : ray x (s+p+p) (i+1)=ray x (s+p) (i+1)
  · exact Or.inl ((h.later (by omega)).extend e)
  have a : ray x (s+p) (i+1)≠ray x s (i+1) := by
    intro u
    exact e ((h.extend u).later (show s≤s+p by omega) _ (Int.le_refl _))
  have b : Returns x (i+1) s (p+p) := by
    have earlier := h.times 2
    rw [Nat.mul_two] at earlier
    apply earlier.extend
    rw [←Nat.add_assoc]
    exact (show ∀a b c : Bool,a≠b → b≠c → a=c by decide) _ _ _ e a
  refine Or.inr ⟨by rwa [Int.add_sub_cancel],b,?_⟩
  intro t ht
  apply (show ∀a b : Bool,a≠b → a= !b by decide)
  induction ht with
  | refl => exact a
  | @step t ht ih =>
    have l : s≤t := ht
    intro same
    have u := (h.later (show s≤t+1 by omega)).extend same
    have z := u.later (show t+1≤t+p by omega) _ (Int.le_refl _)
    rw [Nat.add_assoc,(b.later ht) _ (Int.le_refl _)] at z
    exact ih z.symm

theorem Jump.before (h : Jump x i s p) : Low x (i-1) s := by
  intro t ht
  cases v : ray x t (i-1) with
  | false => rfl
  | true =>
    have e := h.flip (t+1) (by omega)
    rw [show t+1+p=t+p+1 by omega,advance,advance,
      h.prior.later ht (i-1) (Int.le_refl _),h.prior.later ht (i-2) (by omega),v] at e
    simp [localRule] at e

/-- The bit beyond a jump latches high at the first pulse. -/
theorem Jump.latch (h : Jump x i s p) : High x (i+1) (s+p+1) := by
  have u (t : Nat) (ht : s≤t) :
      ray x (t+1) (i+1)=(ray x t i || ray x t (i+1)) := by
    rw [advance,show i+1-2=i-1 by omega,Int.add_sub_cancel,h.before _ ht]
    simp [localRule]
  have stay (a b : Nat) (e : ray x a (i+1)=true) (sa : s≤a) (ab : a≤b) :
      ray x b (i+1)=true := by
    induction ab with
    | refl => exact e
    | @step b ab ih =>
      have l : a≤b := ab
      rw [u b (by omega),ih,Bool.or_true]
  intro t ht
  cases v : ray x s i with
  | true => exact stay (s+1) t (by rw [u _ (by omega),v,Bool.true_or]) (by omega) (by omega)
  | false =>
    apply stay (s+p+1) t _ (by omega) ht
    rw [u _ (by omega),h.flip _ (by omega),v]
    rfl

theorem Jump.echo (h : Jump x i s p) (ht : s+p+1≤t) :
    ray x (t+1) (i+2)= !ray x t i := by
  rw [advance,Int.add_sub_cancel,show i+2-1=i+1 by omega,h.latch _ ht]
  simp [localRule]

theorem Jump.again (h : Jump x i s p) : Flips x (i+2) (s+p+2) p := by
  intro t ht
  cases t with
  | zero => omega
  | succ t =>
    rw [show t+1+p=t+p+1 by omega,h.echo (by omega),h.echo (by omega),h.flip _ (by omega)]

end Rule30.WriteChain.Scan.West
