import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateJump

/-!
Compile a truth table backwards. When prepending a bit, positive inputs
shift by one. Zero jumps to the nearest slot carrying that bit. The total
extra pulse budget telescopes, so it costs at most thirteen charge words.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

def eval : List Nat → Nat → Nat
  | [], i => i
  | r::q, i => eval q (next r i)

/-- A suffix remembers its nearest zero and one, including the fallback
    values carried by input counts zero and one on the empty suffix. -/
structure Table where
  hit : Bool → Nat
  code : List Nat

namespace Table

def push (b : Bool) (u : Table) : Table :=
  ⟨fun d => if d=b then 0 else u.hit d+1,u.hit b::u.code⟩

def build : Nat → (Nat → Bool) → Table
  | 0,_ => ⟨Bool.toNat,[]⟩
  | k+1,f => push (f 0) (build k (fun i => f (i+1)))

variable (k : Nat) (f : Nat → Bool)

theorem size : (build k f).code.length=k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [build,push,List.length_cons,ih]

theorem cost : let u := build k f
    u.code.sum+u.hit false+u.hit true=k+1 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have a := ih (fun i => f (i+1))
    cases b : f 0 <;> simp only [build,push,b,List.sum_cons,ite_false,ite_true,
      Bool.false_eq_true,Bool.true_eq_false] <;> omega

theorem bound (b : Bool) : (build k f).hit b≤k+b.toNat := by
  induction k generalizing f with
  | zero => simp [build]
  | succ k ih =>
    have h := ih (fun i => f (i+1))
    rw [build,push]
    dsimp only
    split <;> omega

theorem hit_ok (b : Bool) (e : k+b.toNat≤12) : eval (build k f).code ((build k f).hit b)=b.toNat := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    let p := build k (fun i => f (i+1))
    have l : p.hit b≤11 := by
      have u : p.hit b≤k+b.toNat := bound _ _ _
      omega
    change eval (p.hit (f 0)::p.code) (if b=f 0 then 0 else p.hit b+1)=_
    have m := ih (fun i => f (i+1)) (by omega)
    by_cases a : b=f 0
    · rw [if_pos a,eval,next,if_pos rfl,←a]
      exact m
    rw [if_neg a,eval,next,if_neg (by omega),
      show min (p.hit b+1) 12-1=p.hit b by omega]
    exact m

theorem decode (e : k≤12) (u : i<k) : eval (build k f).code i=(f i).toNat := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    let p := build k (fun i => f (i+1))
    change eval (p.hit (f 0)::p.code) i=_
    cases i with
    | zero =>
      rw [eval,next,if_pos rfl]
      have v : (f 0).toNat≤1 := by cases f 0 <;> decide
      exact hit_ok k (fun i => f (i+1)) (f 0) (by omega)
    | succ i =>
      rw [eval,next,if_neg (by omega),Nat.min_eq_left (by omega : i+1≤12),
        Nat.add_sub_cancel]
      exact ih (i:=i) (fun i => f (i+1)) (by omega) (by omega)

def normalized (f : Nat → Bool) (i : Nat) := f i ^^ f 0
def rest (f : Nat → Bool) := build 12 (fun i => normalized f (i+1))
def compile (f : Nat → Bool) := (rest f).hit false::(rest f).code

theorem length : (compile f).length=13 := by rw [compile,List.length_cons,rest,size]

theorem budget : (compile f).sum≤13 := by
  have h : (rest f).code.sum+(rest f).hit false+(rest f).hit true=13 := cost 12 _
  rw [compile,List.sum_cons]
  omega

theorem lookup (i : Nat) : eval (compile f) i=(normalized f (min i 12)).toNat := by
  rw [compile,eval,next]
  by_cases h : i=0
  · subst i
    rw [if_pos rfl,show normalized f (min 0 12)=false by
      unfold normalized;rw [Nat.min_eq_left (by decide)];cases f 0 <;> rfl]
    exact hit_ok 12 (fun i => normalized f (i+1)) false (by decide)
  rw [if_neg h]
  have e := decode (i:=min i 12-1) 12 (fun i => normalized f (i+1))
    (by decide) (by omega)
  change eval (rest f).code (min i 12-1)=(normalized f (min i 12-1+1)).toNat at e
  rw [show min i 12-1+1=min i 12 by omega] at e
  exact e

end Table

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
