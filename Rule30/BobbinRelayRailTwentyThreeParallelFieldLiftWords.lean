import Rule30.BobbinRelayRailTwentyThreeParallelFieldLift

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Finite temporal factors encoded as ternary naturals, least-significant digit last in inverse time. Length is supplied separately, so leading zeroes are retained.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def digit : Carry → Nat
  | cold => 0
  | warm => 1
  | hot => 2

def last (w : Nat) : Carry :=
  match w%3 with
  | 0 => cold
  | 1 => warm
  | _ => hot

def word (a : Ray) (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 3*word a t k + digit (a (t+k))

variable {a : Ray} {b : Bool} {t k j m n d : Nat}

theorem less (c : Carry) : digit c<3 := by cases c <;> decide

theorem top (a : Ray) (t n : Nat) : last (word a t (n+1))=a (t+n) := by
  rw [word,last,show (3*word a t n + digit (a (t+n)))%3=digit (a (t+n)) by
    have := less (a (t+n));omega]
  cases a (t+n) <;> rfl

theorem rest (a : Ray) (t n : Nat) : word a t (n+1)/3=word a t n := by
  rw [word]
  have := less (a (t+n));omega

theorem bound (a : Ray) (t n : Nat) : word a t n<3^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [word,Nat.pow_succ]
    have := less (a (t+n));omega

theorem extend (a : Ray) (t m n : Nat) :
    word a t (m+n)=word a t m*3^n+word a (t+m) n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [Nat.add_succ,word,word,ih,Nat.pow_succ,←Nat.add_assoc t]
    rw [←Nat.mul_assoc,Nat.mul_comm _ 3]
    omega

theorem nextWord (a : Ray) (t n : Nat) : word a t (n+1)%3^n=word a (t+1) n := by
  rw [Nat.add_comm n 1,extend,Nat.mul_comm (word _ _ _),Nat.mul_add_mod,Nat.mod_eq_of_lt (bound _ _ _)]

theorem slice (a : Ray) (t n j m : Nat) (h : j+m≤n) :
    word a t n / 3^(n-(j+m)) % 3^m=word a (t+j) m := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,extend a t (j+m)]
  have e : 3^v>0 := Nat.pow_pos (by decide)
  rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ e,
    Nat.div_eq_of_lt (bound _ _ _),Nat.zero_add,extend,Nat.mul_comm (word _ _ _),Nat.mul_add_mod,
    Nat.mod_eq_of_lt (bound _ _ _)]

theorem repeats (h : Cycle a d) (t n : Nat) : word a (t+d) n=word a t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,word,ih,show t+d+n=t+n+d by omega,h]

def incoming : Carry → Carry → List Carry
  | cold,hot => [warm]
  | cold,_ => [cold]
  | warm,hot => [hot]
  | warm,_ => []
  | hot,cold => [hot]
  | hot,warm => [warm,hot]
  | hot,hot => [cold]

theorem previous (a : Ray) (b : Bool) (h : Legal a) (t : Nat) :
    a (t+1) ∈ incoming (move a b (t+1)) (move a b t) := by
  have test (z u w : Carry) (l : z=warm → u=hot)
      (e : w.opened=(w.bit || u.bit)) : z ∈ incoming (z.next w.bit) w := by
    revert l e
    cases z <;> cases u <;> cases w <;> decide
  rw [move]
  exact test _ _ _ (h t) (openBit _ _ _)

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
