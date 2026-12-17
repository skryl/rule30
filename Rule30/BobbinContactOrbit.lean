import Rule30.BobbinContactUse

/-! Every 8,388,608 ticks the very same wire accumulates another XOR of the first operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

theorem forward (q t s : Nat) : walk q (s+t)=walk (walk q s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [←Nat.add_assoc,walk,ih];rfl

theorem switch (q t : Nat) (a : Bool) : walk (q ^^^ a.toNat) t=(walk q t ^^^ a.toNat) := by
  cases a
  · simp
  rw [Bool.toNat_true]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [walk,ih,walk,Watched.Control.Motion.Vault.Ray.hop,Watched.Control.Motion.Vault.Ray.hop,
      Nat.shiftRight_xor_distrib,Nat.shiftRight_xor_distrib,show (1:Nat)>>>1=0 by decide,
      show (1:Nat)>>>2=0 by decide,Nat.xor_zero,Nat.xor_zero,
      Nat.xor_assoc,Nat.xor_comm 1,Nat.xor_assoc]

def pulse (n : Nat) (a b : Bool) (t : Nat) := real n a b t (bit n t)

theorem alternates (n : Nat) (a b : Bool) (t : Nat) :
    pulse n a b (t+8388608)=(pulse n a b t ^^ a) := by
  rw [pulse,pulse,anchorBit,anchorBit,Nat.add_comm,forward,half,switch,Nat.testBit_xor]
  cases a <;> rfl

theorem repeated (n : Nat) (a b : Bool) (t m : Nat) :
    pulse n a b (t+16777216*m)=pulse n a b t := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,show t+16777216*m+16777216=
      t+16777216*m+8388608+8388608 by omega,alternates,alternates,ih]
    simp

theorem recurrence (n : Nat) (a b : Bool) (m : Nat) :
    let u := write+16777216*m
    let v := read+16777216*m
    pulse n a b u=(!(a && b)) ∧ pulse n a b v=(!(a && b)) ∧
      pulse n a b (u+8388608)=(!a || b) ∧ pulse n a b (v+8388608)=(!a || b) := by
  have f : pulse n a b write=(!(a && b)) := (pair _ _ _).1
  have g : pulse n a b read=(!(a && b)) := (pair _ _ _).2
  dsimp only
  rw [alternates,alternates,repeated,repeated,f,g]
  cases a <;> cases b <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
