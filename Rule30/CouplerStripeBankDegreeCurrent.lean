import Rule30.CouplerStripeBankDegreeRelabel

/-! The decision depends on the current raw word. Reinterpreting the same row after an arbitrary delay needs no external restoration or replacement. -/
namespace Rule30.WriteChain.Bank.Degree
open Carrier (Agree ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Strip.Head.Train.Compare.Order.Bridge.Bank.Relay (slot record)
open Plan.Packed (ones ones_bit)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {t i n : Nat} {w : Word} {q : Bool}

theorem current (h : installed x t n w q) (u : Nat) :
    installed x (t+u) n (relabel t u w) (ray x (t+u) (tap n)) := by
  have e := Relay.congruent t n w
  have a := enough t n w
  have m : installed x (t+u) n (record x (t+u)) (ray x (t+u) (tap n)) :=
    ⟨Relay.canonical (k:=n) (a:=phase t n w+u) (by omega) (by omega) (follows h u),
      rfl,feed h u⟩
  exact Relay.equivalent m (fun j l => Projection.lower h l u)

theorem renewed (h : installed x t n w q) (u : Nat) :
    installed x (t+u) n (record x (t+u)) (ray x (t+u) (tap n)) :=
  Relay.equivalent (current h u) (fun _ l => (Projection.lower h l u).symm)

theorem rebase (t i u k : Nat) (w : Word) :
    delta t i u k w=delta (t+u) i 0 k (relabel t u w) := by
  obtain ⟨y,h⟩ := Shield.possible t i w false
  have a := elapsed h (Nat.le_refl _) u k
  have b := elapsed (current h u) (Nat.le_refl _) 0 k
  rw [Nat.add_zero,a,Bool.xor_right_inj] at b
  exact b

theorem transition (h : installed x t n w q) (l : i≤n) (u k : Nat) :
    ray x (t+u+k) (tap i)=
      (ray x (t+u) (tap i) ^^ delta (t+u) i 0 k (record x (t+u))) := by
  have g := elapsed (renewed h u) l 0 k
  rwa [Nat.add_zero] at g

theorem sign (t i u k : Nat) :
    parity i (delta t i u k)=parity i (delta (t+u) i 0 k) := by
  rw [←permute i t u _ (depends (t+u) i 0 k)]
  congr 1
  exact funext (rebase _ _ _ _)

theorem rising (t i k : Nat) :
    parity i (delta (t+choose t i+4*k) i 0 1)=true := by
  rw [Nat.add_assoc,←sign]
  exact selected _ _ _

end Rule30.WriteChain.Bank.Degree
