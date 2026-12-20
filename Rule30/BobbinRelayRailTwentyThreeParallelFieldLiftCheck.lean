import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftWords

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Soundness of the executable local relation. It checks both directions of the Rule 30 ray law. The backward check explores all small masked alternatives.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def base (n x : Nat) (z : Carry) := if n=0 then z else last x

def backward : Nat → Nat → Carry → (Nat → Bool) → Bool
  | 0,_,_,f => f 0
  | n+1,x,z,f =>
    backward n (x/3) z fun r =>
      (incoming (last x) (base n (x/3) z)).all fun c => f (3*r+digit c)

def forward : Nat → Nat → Bool → Nat
  | 0,_,_ => 0
  | n+1,x,b =>
    let u := forward n (x/3) b
    let c := if n=0 then b else (last u).bit
    3*u+digit ((last x).next c)

variable {a : Ray} {b : Bool} {t k j m n d : Nat}

theorem nearer (a : Ray) (t n : Nat) :
    base n (word a (t+1) n) (a t)=a (t+n) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [base,if_neg (by omega),top,show t+1+n=t+(n+1) by omega]

theorem checked {f : Nat → Bool} (h : Legal a)
    (p : backward n (word (move a b) (t+1) n) (move a b t) f=true) :
    f (word a (t+1) n)=true := by
  induction n generalizing f with
  | zero => exact p
  | succ n ih =>
    rw [backward,rest,top,nearer] at p
    have u := List.all_eq_true.mp (ih p)
    rw [word,show t+1+n=t+n+1 by omega]
    rw [show t+1+n=t+n+1 by omega] at u
    exact u _ (previous _ _ h _)

theorem advanced (a : Ray) (b : Bool) (t n : Nat) :
    forward n (word a (t+1) n) (move a b t).bit=word (move a b) (t+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forward,rest,top,ih,word]
    have e : (if n=0 then (move a b t).bit else (last (word (move a b) (t+1) n)).bit)=
        (move a b (t+n)).bit := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [if_neg (by omega),top,show t+1+n=t+(n+1) by omega]
    simp only [e,show t+1+n=t+n+1 by omega]
    rfl

def oneOf (z : Carry → Bool) := z cold && z warm && z hot

theorem choose {z : Carry → Bool} (h : oneOf z=true) (c : Carry) : z c=true := by
  simp only [oneOf,Bool.and_eq_true] at h
  cases c
  · exact h.1.1
  · exact h.1.2
  exact h.2

theorem skip {d : Nat} (p : Cycle a (d+1)) (P : Nat → Bool)
    (h : ∀t,P (word a (t+1) n)=true) (t : Nat) : P (word a t n)=true := by
  rw [←repeats p t,←Nat.add_assoc]
  exact h _

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
