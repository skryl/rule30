import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryStock
import Rule30.ComplexityHorizonWindow

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
A moving window in the internal coordinates reads a fixed six-cell physical
word. After the certified input ends, discard uncertain rays.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

open Horizon (Seen masked trim nex)

namespace Check
variable (code : Nat)

def Face (x : Tape) (j : Nat) : Prop :=
  ∀i : Fin 6, x (j+i.val)=Nat.testBit code i.val

def matchWord (a j : Nat) :=
  decide (∀i : Fin 6, a.testBit (j+i.val)=Nat.testBit code i.val)

def scan (w a m u j : Nat) (last : Bool) : Nat → Bool
  | 0 => true
  | k+1 =>
    decide (j+6≤w) &&
      (matchWord code a j == (last && decide (k=0))) &&
      match m with
      | 0 =>
        let d := trim a
        decide (d≤j+1) && scan (w-d) (nex a 0 >>> d) 0 0 (j+1-d) last k
      | v+1 => scan w (masked w a (u%4)) v (u >>> 2) (j+1) last k

variable {w a u : Nat}

theorem matched (f : Window x n w a.testBit) (l : j+6≤w) :
    Face code x (n+j) ↔ matchWord code a j=true := by
  unfold Face matchWord
  rw [decide_eq_true_eq]
  exact forall_congr' fun i => by rw [Nat.add_assoc,f _ (by omega)]

theorem checked (f : Window x n w a.testBit) (h : Seen x n m u)
    (c : scan code w a m u j b k=true) (l : t<k) :
    Face code (steps x t) (n+j+t) ↔ b=true ∧ t+1=k := by
  induction k generalizing t x n j w a m u with
  | zero => omega
  | succ k ih =>
    rw [scan.eq_def,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
    obtain ⟨⟨g,d⟩,e⟩ := c
    cases t with
    | zero =>
      rw [Nat.add_zero]
      change Face code x (n+j) ↔ _
      rw [matched code f g,d,Bool.and_eq_true,decide_eq_true_eq]
      exact and_congr_right fun _ => by omega
    | succ t =>
      rw [show t+1=1+t by omega,steps_add,show n+j+(1+t)=n+(j+1)+t by omega]
      cases m with
      | zero =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at e
        have q := ih (Horizon.tail f (by omega)) (by trivial : Seen (push x) _ 0 0) e.2
          (show t<k by omega)
        rw [show n+trim a+(j+1-trim a)+t=n+(j+1)+t by omega] at q
        exact q.trans (and_congr_right fun _ => by omega)
      | succ m =>
        rw [Horizon.Seen] at h
        have y := Horizon.forward f (by omega)
        rw [h.1] at y
        have q := ih y h.2 e (show t<k by omega)
        exact q.trans (and_congr_right fun _ => by omega)

end Check

abbrev Face := Check.Face 2
abbrev scan := Check.scan 2

theorem checked {w a u : Nat} (f : Window x n w a.testBit) (h : Seen x n m u)
    (c : scan w a m u j b k=true) (l : t<k) :
    Face (steps x t) (n+j+t) ↔ b=true ∧ t+1=k :=
  Check.checked 2 f h c l

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
