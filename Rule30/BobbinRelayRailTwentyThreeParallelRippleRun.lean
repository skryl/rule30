import Rule30.BobbinRelayRailTwentyThreeParallelRipple

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Arbitrarily long ripple addition, least significant bit first.
The compiled load depends on the two input lists and the chosen
continuation alone. Even the first carry may be a generated bit.
-/

namespace Ripple
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

abbrev Program := List (Bool × Bool)

def compile : Program → Tape → Tape
  | [],s => s
  | (a,b)::p,s => load a b (compile p s)

def number (f : Bool × Bool → Bool) : Program → Nat
  | [] => 0
  | u::p => (f u).toNat+2*number f p

def output (x : Tape) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (steps x 4 (n+6)).toNat+2*output (steps x 12) (n+20) k

def endBit (x : Tape) (n k : Nat) := steps x (12*k) (n+20*k)

variable {x s : Tape} {n k : Nat} {p : Program}

theorem equation (c a b : Bool) :
    c.toNat+a.toNat+b.toNat=(sum c a b).toNat+2*(Parallel.carry c a b).toNat := by
  decide +revert +kernel

theorem next (x : Tape) (n k : Nat) :
    endBit x n (k+1)=endBit (steps x 12) (n+20) k := by
  unfold endBit
  rw [show 12*(k+1)=12+12*k by omega,steps_add,
    show n+20*(k+1)=n+20+20*k by omega]

theorem run (hn : 2≤n) (d : drop x (n+1)=compile p s) :
    (x n).toNat+number Prod.fst p+number Prod.snd p=
      output x n p.length+2^p.length*(endBit x n p.length).toNat ∧
    drop (steps x (12*p.length)) (n+20*p.length+1)=s := by
  induction p generalizing n x with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,number,output,endBit,
      Nat.pow_zero,Nat.one_mul,Nat.zero_add]
    exact ⟨rfl,d⟩
  | cons u p ih =>
    obtain ⟨a,b⟩ := u
    rw [compile] at d
    obtain ⟨u,v,w⟩ := add hn d
    obtain ⟨e,f⟩ := ih (n:=n+20) (by omega) w
    rw [v] at e
    rw [List.length_cons,number,number,output,u,next,Nat.pow_succ,
      Nat.mul_comm (2^p.length),Nat.mul_assoc 2,
      show 12*(p.length+1)=12+12*p.length by omega,steps_add,
      show n+20*(p.length+1)=n+20+20*p.length by omega]
    have g := equation (x n) a b
    exact ⟨by dsimp only;omega,f⟩

def samples (y : Row) (t u : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (Rule30.run y (t+4) (↑(t+4:Nat)-↑(u+6:Nat))).toNat+
      2*samples y (t+12) (u+20) k

theorem observe (x : Tape) (t n : Nat) (k : Nat) :
    samples (row x) t n k=output (steps x t) n k := by
  induction k generalizing t n with
  | zero => rfl
  | succ k ih =>
    rw [samples,output,ih,←steps_add]
    have e : Rule30.run (row x) (t+4) (↑(t+4:Nat)-↑(n+6:Nat))=steps x (t+4) (n+6) := by
      rw [←run_eq]
      simp only [atTime,Cascade.frame,Int.zero_add]
    rw [e,←steps_add]

theorem arithmetic (hn : 2≤n) (d : drop x (n+1)=compile p s) :
    (x n).toNat+number Prod.fst p+number Prod.snd p=
      samples (row x) 0 n p.length + 2^p.length*
        (Rule30.run (row x) (12*p.length) (↑(12*p.length:Nat)-↑(n+20*p.length:Nat))).toNat := by
  rw [observe]
  have h := (run hn d).1
  unfold endBit at h
  rw [←run_eq] at h
  simpa only [atTime,Cascade.frame,Int.zero_add,steps] using h

end Ripple

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
