import Rule30.CouplerStripeBankDegreePhase

/-! Each block of samples on the same physical orbit enumerates the register exactly once. This remains true at every later block start. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {s n : Nat}

theorem close (h : splitAtOne x) (l : ready x n≤s) {a b : Nat} (p : a≤b)
    (q : b<2^n) (e : ∀i : Nat,i<n → observe x (s+4*a) i=observe x (s+4*b) i) :
    a=b := by
  obtain ⟨k,r⟩ := countTicks h (by omega) (by omega) (by omega) e
  cases k with
  | zero => rw [Nat.mul_zero] at r; omega
  | succ k => rw [Nat.mul_succ,span] at r; omega

theorem distinct (h : splitAtOne x) (l : ready x n≤s) {a b : Nat}
    (p : a<2^n) (q : b<2^n) (e : ∀i : Nat,i<n → observe x (s+4*a) i=observe x (s+4*b) i) :
    a=b := by
  rcases Nat.le_total a b with v|v
  · exact close h l v q e
  exact (close h l v p (fun i u => (e i u).symm)).symm

def visit (x : Row) (n s : Nat) (z : Word) (k : Nat) :=
  k<2^n ∧ ∀i : Nat,i<n → observe x (s+4*k) i=z i

theorem once (h : splitAtOne x) (l : ready x n≤s) (w : Word) :
    ∃k,visit x n s w k ∧ ∀r,visit x n s w r → r=k := by
  have a := set h s w n l
  exact ⟨_,⟨size _ _ _ _,a⟩,fun _ d => distinct h l d.1 (size _ _ _ _)
    (fun j b => (d.2 j b).trans (a j b).symm)⟩

def contact (x : Row) (n t : Nat) (f : Table) :=
  ray x t (↑(rank x n)-1)=false ∧
  ray x t (↑(rank x n)-2)=f (observe x t) ∧
  observe x (t+1) n=(observe x t n ^^ f (observe x t))

theorem physical (h : splitAtOne x) (l : ready x n≤s) (k : Nat) :
    contact x n (s+4*k) (actual x s n) := by
  have a : ready x n≤s+4*k := by omega
  have z := driven h l a (by omega)
  refine ⟨(clock h n).guard a,z,?_⟩
  rw [←z]
  exact localWrite h a

structure Cycle (x : Row) (n s : Nat) (f : Table) : Prop where
  usesLower : uses n f
  full : parity n f=true
  action : ∀k,contact x n (s+4*k) f
  sweep : ∀u : Nat,∀w : Word,
    ∃k,visit x (n+1) (s+4*u) w k ∧ ∀r,visit x (n+1) (s+4*u) w r → r=k

theorem everyRank (h : splitAtOne x) (n : Nat) :
    ∃d : Nat,d<4 ∧
      let s := ready x (n+1)+d
      Cycle x n s (actual x s n) := by
  have a : ready x n≤ready x (n+1) := settled h (Nat.le_succ n)
  obtain ⟨d,p,b⟩ := found h a
  exact ⟨d,p,reads _ _ _,b,physical h (by omega),fun _ => once h (by omega)⟩

end Rule30.WriteChain.Bank.Degree
