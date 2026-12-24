import Rule30.CouplerStripeBankDegreeNet

/-! One fixed orbit has complete sweeps at all widths. Each block of four ordinary ticks changes every settled tap by an odd table in its lower bits. No choice of starting date modulo four is needed. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {s : Nat}

structure Counter (x : Row) (s n : Nat) : Prop where
  allWords : ∀u : Nat,∀w : Word,
    ∃k,visit x (n+1) (s+4*u) w k ∧ ∀r,visit x (n+1) (s+4*u) w r → r=k
  lowerOnly : ∀i,i≤n → ∀k : Nat,uses i (block x s i (4*k))
  degree : ∀i,i≤n → ∀k : Nat,parity i (block x s i (4*k))=decide (k%2=1)
  update : ∀i,i≤n → ∀u k : Nat,
    observe x (s+4*u+4*k) i=
      (observe x (s+4*u) i ^^ block x s i (4*k) (observe x (s+4*u)))

theorem bank (h : splitAtOne x) (n : Nat) (p : ready x (n+1)≤s) :
    Counter x s n := by
  have a (i : Nat) (l : i≤n) : ready x i≤s := Nat.le_trans (settled h (by omega)) p
  exact ⟨fun _ => once h (by omega),fun _ _ _ => subset _ _ _ _,
    fun i l => coefficient h (a i l),fun i l _ _ =>
      evolution h (a i l) (Nat.le_trans (a i l) (Nat.le_add_right _ _)) (by omega) _⟩

structure Tower (x : Row) : Prop where
  growing : ∀i j : Nat,i<j → rank x i<rank x j
  clocked : ∀n s : Nat,ready x (n+1)≤s → Counter x s n
  pulses : ∀n : Nat,∃d : Nat,d<4 ∧ atPhase x n d
  together : ∃d : Nat,d<4 ∧ common x d

theorem tower (h : splitAtOne x) : Tower x :=
  ⟨fun _ _ => taller h,fun n _ => bank h n,everyRank h,unbounded h⟩

theorem fixed : Tower seed := tower defect

theorem loadedTower {t n : Nat} {w : Word} {q : Bool} (h : installed x t n w q) :
    Tower (later x t) := tower (alignedRow h)

theorem original (x : Row) (t u i : Nat) :
    observe (later x t) u i=Rule30.run x (4*t+u) (↑(dest x t i)-↑(4*t+u : Nat)) := by
  rw [observe,later,←Carrier.add]
  rfl

theorem physicalTower (m : Nat) (z : Word) :
    Tower (prepare m z) := by
  have a := loadedTower (start m z)
  rwa [later,show ray (prepare m z) (4*0)=prepare m z by funext j;simp [ray,Rule30.run]] at a

end Rule30.WriteChain.Bank.Degree
