import Rule30.ForwardLoomToll

/-! A literal copy construction for the Queue launch rank.
The number of long routes is certified afterwards. -/
namespace Rule30.ForwardLoom.Toll
open Rotor.Front.Pair.Compass.Queue (launch formula body)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (raw)
open Focus.Path (seed)

def copies (n : Nat) (w : Bits) := (List.replicate n w).flatten
def weight : Nat → Nat
  | 0 => 0
  | n+1 => 6+8*weight n

def tiles : Bits → Bits
  | [] => []
  | b::w => [true,true,true,true,b,b] ++ copies 8 (tiles w)

def period := (seed Sieve.program).P
def scale := 2^(Focus.orderOf (raw Sieve.program)-6)
def meter (w : Bits) := copies scale (true::tiles w)
def extent (n : Nat) := scale*(weight n+1)

theorem copies_size (n : Nat) (w : Bits) :
    (copies n w).length=n*w.length ∧ (copies n w).count true=n*w.count true := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [show copies (n+1) w=w++copies n w from rfl,List.length_append,List.count_append,
      Nat.succ_mul,Nat.succ_mul,ih.1,ih.2]
    omega

theorem portions (w : Bits) :
    (tiles w).length=weight w.length ∧ (tiles w).count true=body w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [tiles,List.length_append,List.count_append,(copies_size ..).1,(copies_size ..).2,
      ih.1,ih.2,List.length_cons,List.length_cons,List.length_cons,List.length_cons,
      List.length_cons,List.length_cons,List.length_cons,weight,body]
    cases b <;> simp <;> omega

theorem factor : 64*scale=period := by
  have h : 6≤Focus.orderOf (raw Sieve.program) := by decide +kernel
  rw [scale,show 64=2^6 by decide,←Nat.pow_add,Nat.add_sub_of_le h,period,
    seed,Focus.power]

theorem expansion (w : Bits) :
    (meter w).length=extent w.length ∧
    64*(meter w).count true=period*launch 0 w := by
  rw [meter,(copies_size ..).1,(copies_size ..).2,List.length_cons,List.count_cons_self,
    (portions w).1,(portions w).2,←Nat.mul_assoc,factor,formula,Nat.pow_zero,Nat.one_mul]
  exact ⟨rfl,rfl⟩

def script (d : Nat) (u v : Bits) := meter (Sieve.raw d u v true)
def shots (d : Nat) := extent (Sieve.size d)
def clock (d : Nat) := period*Sieve.rank d+price (shots d)
def delay (d : Nat) (u v : Bits) := clock d-Sieve.time d u v

variable {d : Nat} {u v : Bits}

theorem fits (h : Sieve.Fits d u v) : (script d u v).length=shots d := by
  rw [script,(expansion _).1,Sieve.length h true];rfl

theorem balance (h : Sieve.Fits d u v) :
    Sieve.time d u v+delay d u v=clock d ∧
    delay d u v=price (script d u v).length+64*(script d u v).count true := by
  have z : period*launch 0 (Sieve.raw d u v true)+Sieve.time d u v=period*Sieve.rank d := by
    change period*launch 0 (Sieve.raw d u v true)+period*Sieve.age d u v=_
    rw [←Nat.mul_add,Sieve.arrival h]
  rw [fits h,script,(expansion _).2,delay,clock]
  omega

end Rule30.ForwardLoom.Toll
