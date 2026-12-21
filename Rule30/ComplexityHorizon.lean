import Rule30.BobbinLogicTailPrimeWeightTrigger

/-!
A long trit trace packed into a single natural number, two bits per
tick, low bits first. Evaluation of the checker can use shifts directly.
Seen allows any higher bits so that splitting never needs a mask.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
namespace Horizon
variable {x : Tape} {n i w a b t : Nat}

def Seen : Tape → Nat → Nat → Nat → Prop
  | _, _, 0, _ => True
  | x, n, k+1, v => Repeat.border (state (push x) n)=v%4 ∧ Seen (push x) n k (v >>> 2)

def encode : Trace → Nat
  | [] => 0
  | q::u => Repeat.border q+4*encode u

def trit (v : Nat) : Carry := if v%4=0 then cold else if v%4=1 then warm else hot

def word : Nat → Nat → Trace
  | 0,_ => []
  | k+1,v => trit v :: word k (v >>> 2)

theorem length_word (k v : Nat) : (word k v).length=k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [word,List.length_cons,ih]

theorem Seen.future (h : Seen x n t b) : Future x n (word t b) := by
  induction t generalizing x b with
  | zero => rfl
  | succ t ih =>
    rw [Seen] at h
    rw [word,future_cons]
    refine ⟨?_,ih h.2⟩
    unfold trit
    rw [←h.1]
    cases state (push x) n <;> rfl

theorem small (q : Carry) : Repeat.border q<4 := by cases q <;> decide

theorem exact_word (u : Trace) :
    Seen x n u.length (encode u) ↔ Future x n u := by
  induction u generalizing x with
  | nil => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | cons q u ih =>
    rw [List.length_cons,encode,Seen,future_cons,Nat.shiftRight_eq_div_pow]
    have e := small q
    have m : (Repeat.border q+4*encode u)%4=Repeat.border q := by omega
    have k : (Repeat.border q+4*encode u)/2^2=encode u := by omega
    rw [m,k,ih]
    have y : ∀p q,Repeat.border p=Repeat.border q ↔ p=q := by
      intro p q;cases p <;> cases q <;> decide
    rw [y]

theorem Seen.append (h : Seen x n t a) (k : Seen (steps x t) n i b)
    (lo : a<4^t) : Seen x n (t+i) (a+4^t*b) := by
  induction t generalizing x a with
  | zero =>
    have : a=0 := by simpa using lo
    subst a
    simpa using k
  | succ t ih =>
    rw [Seen] at h
    rw [show t+1+i=t+i+1 by omega,Seen,Nat.pow_succ]
    have e : 4^t*4*b=4*(4^t*b) := by rw [Nat.mul_comm (4^t),Nat.mul_assoc]
    rw [e,Nat.shiftRight_eq_div_pow]
    rw [Nat.pow_succ] at lo
    rw [show t+1=1+t by omega,steps_add] at k
    constructor
    · have := h.1;omega
    rw [show (a+4*(4^t*b))/2^2=a>>>2+4^t*b by rw [Nat.shiftRight_eq_div_pow];omega]
    exact ih h.2 k (by rw [Nat.shiftRight_eq_div_pow];omega)

theorem Seen.split (h : Seen x n (t+i) b) :
    Seen x n t b ∧ Seen (steps x t) n i (b >>> (2*t)) := by
  induction t generalizing x b with
  | zero => exact ⟨trivial,by simpa using h⟩
  | succ t ih =>
    rw [show t+1+i=t+i+1 by omega,Seen] at h
    obtain ⟨p,q⟩ := ih h.2
    rw [Seen]
    refine ⟨⟨h.1,p⟩,?_⟩
    rw [←Nat.shiftRight_add,show 2+2*t=2*(t+1) by omega] at q
    rw [show t+1=1+t by omega,steps_add]
    rw [show 2*(1+t)=2*(t+1) by omega]
    exact q

end Horizon
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
