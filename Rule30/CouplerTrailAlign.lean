import Rule30.CouplerTrailTime

/-! Scheduled contact depends only on input syntax, length and a
free extension. Neither the command durations nor the generated
tape are evaluated during setup. -/
namespace Rule30.Coupler.Corridor.Trail
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

def rankAt (n : Nat) := 3*date n
def weight (n : Nat) (a b : Bool) (r : Nat) :=
  2^(30*n+100)+29+23*a.toNat+5*b.toNat+66*r
def total (n : Nat) (a b : Bool) (r : Nat) := 2^(rankAt n+1)*weight n a b r
def duration (w : Word) (a b : Bool) (r : Nat) :=
  total w.length a b r-launch 0 (input w a b)
def depth (w : Word) (a b : Bool) (r : Nat) := 2^74*duration w a b r/33
def raw (b : Bool) := (tile b).flatMap ForwardLoom.Bobbin.Logic.bit

variable (w : Word) (a b : Bool) (r : Nat)

theorem tileMod : body (raw b)%33=0 ∧ (raw b).length=100 := by
  cases b <;> decide +kernel

theorem nextInput (c : Bool) : input (c::w) a b=raw c++input w a b := by
  simp only [input,load,records,lead,List.flatMap_cons,List.flatMap_append,raw,List.append_assoc]

theorem ageMod : launch 0 (input w a b)%33=launch 0 (input [] a b)%33 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [←ih,nextInput,formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
      Queue.append,(tileMod c).2,Nat.add_mod,Nat.add_mod (body (raw c)),
      (tileMod c).1,Nat.mul_mod,show 2^(3*100)%33=1 by decide]
    omega

theorem repeatMod (n k : Nat) : 2^(10*n+k)%33=2^k%33 := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ n ih =>
    rw [show 10*(n+1)+k=10+(10*n+k) by omega,Nat.pow_add,Nat.mul_mod,ih,
      show 2^10%33=1 by decide,Nat.one_mul,Nat.mod_mod]

theorem totalMod (n : Nat) : total n a b r%33=total 0 a b 0%33 := by
  have v : weight n a b r%33=weight 0 a b 0%33 := by
    unfold weight
    have z : 2^(30*n+100)%33=2^(30*0+100)%33 := by
      rw [show 30*n+100=10*(3*n)+100 by omega,repeatMod]
    omega
  rw [total,total,Nat.mul_mod,v,show rankAt n+1=10*(78*n)+202 by unfold rankAt date;omega,
    repeatMod,Nat.mul_mod (2^(rankAt 0+1))]
  rfl

theorem congruent : (2^74*total w.length a b r)%33=
    (2^74*launch 0 (input w a b)+2)%33 := by
  rw [Nat.mul_mod,totalMod,Nat.add_mod,Nat.mul_mod (2^74) (launch 0 _),ageMod]
  cases a <;> cases b <;> decide +kernel

end Rule30.Coupler.Corridor.Trail
