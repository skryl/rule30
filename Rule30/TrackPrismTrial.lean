import Rule30.TrackPrismCut

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

def probe (j A : Nat) := A+7*2^j

def after : Word → Nat
  | [] => 2
  | false::_ => 1
  | true::_ => 0

theorem highDate (j : Nat) (v : Word) :
    probe j (launch j (true::v))=2^(j+1)*(2*(3+2*body v)+1) := by
  rw [probe,Queue.formula,Queue.body,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 7,
    ←Nat.mul_add]
  congr 1;simp [Bool.toNat];omega

theorem lowDate (j : Nat) (v : Word) :
    probe j (launch j (false::v))=2^(j+2)*(2*(1+body v)+1) := by
  rw [probe,Queue.formula,Queue.body,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm 7,
    ←Nat.mul_add]
  congr 1;simp [Bool.toNat];omega

theorem emptyDate (j : Nat) : probe j (launch j [])=2^(j+3) := by
  rw [probe,Queue.vacant,Nat.pow_add,show (2:Nat)^3=8 by rfl];omega

theorem contact (j : Nat) (v : Word) :
    level (probe j (launch j v))=j+after v+1 := by
  cases v with
  | nil => rw [emptyDate,TrackSeed.levelAt];rfl
  | cons b v =>
    cases b
    · rw [lowDate,rank (location ..)];rfl
    rw [highDate,rank (location ..)];rfl

theorem positive (j : Nat) (v : Word) : 0<probe j (launch j v) :=
  Nat.add_pos_left (Queue.range ..).1 _

theorem reach (u : Word) (j : Nat) (v : Word) (d : Nat) :
    OpenTo u (probe j (launch j v)) d ↔ d<depth u (j+after v+1) :=
  cutoff u (positive ..) (contact ..)

theorem admits (u : Word) (j : Nat) (v : Word) :
    OpenTo u (probe j (launch j v)) (depth u (j+2)) ↔ v=[] := by
  rw [reach]
  cases v with
  | nil => exact iff_of_true (TrackStripe.growing u (Nat.lt_succ_self (j+2))) rfl
  | cons b v =>
    cases b
    · exact iff_of_false (Nat.lt_irrefl _) (by simp)
    exact iff_of_false (Nat.not_lt.mpr (Nat.le_of_lt (TrackStripe.growing u (Nat.lt_succ_self (j+1))))) (by simp)

end Rule30.TrackPrism
