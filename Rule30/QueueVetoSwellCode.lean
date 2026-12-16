import Rule30.QueueVetoSwellGrowth
import Rule30.TideWatchAlarm

/-! The western oscillator is identical for all four programs.
Every startup site is affine in the two program bits. Even the XOR
of arbitrarily many selected startup bits cannot hold the answer. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def data (a b : Bool) : Nat :=
  0x201872c94 ^^^ (if a then 0x6ccde5e8 else 0) ^^^ (if b then 0x28dab208 else 0)
def row (a b : Bool) := Tidepool.input (fun i => (data a b).testBit (i.toNat+2))

variable (a b : Bool)

theorem known : Tidepool.Pool (row a b) := Tidepool.pool _

theorem base : Base (row a b) 0 135 := (known a b).1

theorem start : Top (row a b) 6 (data a b) := by
  intro i
  by_cases l : i<2
  · have e : ∀j : Fin 2,row a b (6+↑j.val)=(data a b).testBit j.val := by
      cases a <;> cases b <;> decide +kernel
    exact e ⟨i,l⟩
  rw [row,Tidepool.input,if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

theorem blank (x : Int) (h : x≥40) : row a b x=false := by
  have t := start a b (x-6).toNat
  rw [show 6+((↑(x-6).toNat):Int)=x by omega] at t
  rw [t,Nat.testBit_lt_two_pow]
  exact Nat.lt_of_lt_of_le (show data a b<2^34 by cases a <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem pins : row a b 36=a ∧ row a b 26=b := by cases a <;> cases b <;> decide +kernel

def affine (g : Bool → Bool → Bool) :=
  (g false false ^^ g false true)=(g true false ^^ g true true)

theorem linear (x : Int) : affine (fun a b => row a b x) := by
  unfold affine row Tidepool.input
  split <;> try rfl
  split <;> try rfl
  simp only [data,Nat.testBit_xor,if_true,Bool.false_eq_true,if_false]
  exact (by decide : ∀u v w d : Bool,
    ((u ^^ d ^^ d) ^^ (u ^^ d ^^ w))=((u ^^ v ^^ d) ^^ (u ^^ v ^^ w))) _ _ _ _

def parity (a b c : Bool) : List Int → Bool
  | [] => c
  | i::is => row a b i ^^ parity a b c is

theorem noShortcut (c : Bool) (xs : List Int) : ¬∀a b,parity a b c xs=answer a b := by
  have h : affine (fun a b => parity a b c xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have z := linear x
      unfold affine at *
      simp only [parity]
      exact (by decide : ∀i j k l p q r s : Bool,(i ^^ j)=(k ^^ l) → (p ^^ q)=(r ^^ s) →
        ((i ^^ p) ^^ (j ^^ q))=((k ^^ r) ^^ (l ^^ s))) _ _ _ _ _ _ _ _ z ih
  intro e
  unfold affine at h
  simp only [e] at h
  contradiction

def offset : Nat → Nat
  | 0 => 32
  | 1 => 30
  | 2 => 29
  | _ => 27

def mask (a b : Bool) : Key
  | 0 => true
  | 1 => a
  | 2 => b
  | _ => false

end Rule30.QueueVeto.Swell
