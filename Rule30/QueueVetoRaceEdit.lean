import Rule30.QueueVetoRaceMonitor

/-! The two contacts are real samples before their respective
optional interventions. An edit is confined to a single site on
one tick. No intervention is part of the ordinary run. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Watched.Control.Motion.Vault (Ray.hop)

abbrev Changes := Nat → Option Nat

def pulses (a i j : Bool) : Changes := fun t =>
  if t=16 ∧ i then some 35 else if t=due (a ^^ i) ∧ j then some 34 else none

def edit (x : Row) (t : Nat) : Option Nat → Row
  | none => x
  | some c => fun p => if p=↑c+↑t then !(x p) else x p

def film (x : Row) (ch : Changes) : Nat → Row
  | 0 => x
  | t+1 => Rule30.step (edit (film x ch t) t (ch t))

def movie (a b i j : Bool) := film (row a b) (pulses a i j)
def column (a b i j : Bool) (t : Nat) := movie a b i j t 17
def expected (a b i j : Bool) := answer (a ^^ i) (b ^^ j)

theorem natural (a b : Bool) (t : Nat) : movie a b false false t=run (row a b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold movie at *
    rw [film,ih,run]
    simp [pulses,edit]

namespace Packed

def alter (d z : Nat) : Option Nat → Nat
  | none => z
  | some c => z ^^^ 2^(c+d)

def lane (d z : Nat) (ch : Changes) : Nat → Nat
  | 0 => z
  | t+1 => Ray.hop (alter d (lane d z ch t) (ch t))

variable {x : Row} {d z : Nat}

theorem altered {t : Nat} (h : Top x (↑t-↑d) z) (v : Option Nat) :
    Top (edit x t v) (↑t-↑d) (alter d z v) := by
  cases v with
  | none => exact h
  | some c =>
    intro k
    simp only [edit,alter,h k,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : c+d=k
    · rw [if_pos (by omega),decide_eq_true e]
      simp
    rw [if_neg (by omega),decide_eq_false e]
    simp

theorem tracked (h : Top x (-↑d) z) (ch : Changes) (t : Nat) :
    Top (film x ch t) (↑t-↑d) (lane d z ch t) := by
  induction t with
  | zero => simpa only [film,lane,Int.natCast_zero,Int.zero_sub] using h
  | succ t ih =>
    intro k
    have e := (altered ih (ch t)).run 1 k
    rw [Ruler.frame,show (t:Int)-↑d+↑k+↑(1:Nat)=↑(t+1:Nat)-↑d+↑k by omega] at e
    exact e

end Packed

end Rule30.QueueVeto.Race
