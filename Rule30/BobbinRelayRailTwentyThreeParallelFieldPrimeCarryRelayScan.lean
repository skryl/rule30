import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayAddress

/-!
A stationary receiver checks a short diagonal pattern of neighbouring
cells. This verifier rules out every possible response at earlier times.
It discards uncertain rays once the certified driving trits run out.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Monitor
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Horizon (Seen masked trim nex)

variable {x s : Tape} {n i j k l m r t w a u : Nat} {b d : Bool} {v : Trace}

def packet (b d : Bool) := digits "0200212201220" ++
  if b then (if d then digits "2001" else digits "20021220122021") else digits "21"

def Event (x : Tape) (n : Nat) := ∃b d, Future x n (packet b d)

def miss : Nat → Nat → Nat → Nat → Nat → Trace → Bool
  | _,_,_,_,_,[] => false
  | w,a,m,u,j,q::v =>
    decide (2≤j ∧ j≤w) &&
    (readEnd (j-2) a != q ||
      match m with
      | 0 =>
        let d := trim a
        miss (w-d) (nex a 0 >>> d) 0 0 (j-d) v
      | l+1 => miss w (masked w a (u%4)) l (u >>> 2) j v)

theorem rejected (f : Window x n w a.testBit) (h : Seen x n m u)
    (c : miss w a m u j v=true) : ¬ Future x (n+j) v := by
  intro e
  induction v generalizing x n j w a m u with
  | nil => contradiction
  | cons q v ih =>
    rw [future_cons] at e
    rw [miss.eq_def,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨⟨l,g⟩,p⟩ := c
    have y : Window x n (j-2+2) a.testBit := fun i hi => f _ (by omega)
    have z := Twin.emit y
    rw [Nat.sub_add_cancel l,e.1] at z
    rw [←z,bne_self_eq_false,Bool.false_or] at p
    cases m with
    | zero =>
      have r := Horizon.loose a
      have d := Horizon.tail f (by omega)
      refine ih d (by trivial : Seen (push x) _ 0 0) p ?_
      rw [show n+trim a+(j-trim a)=n+j by omega]
      exact e.2
    | succ m =>
      rw [Horizon.Seen] at h
      have y' := Horizon.forward f (by omega)
      rw [h.1] at y'
      exact ih y' h.2 p e.2

def scan (w a m u j : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    decide (2≤j ∧ j≤w) &&
      (decide (∀b d,miss w a m u j (packet b d)=true)) &&
      match m with
      | 0 =>
        let d := trim a
        scan (w-d) (nex a 0 >>> d) 0 0 (j+1-d) k
      | l+1 => scan w (masked w a (u%4)) l (u >>> 2) (j+1) k

theorem checked (f : Window x n w a.testBit) (h : Seen x n m u)
    (c : scan w a m u j k=true) (l : t<k) : ¬ Event (steps x t) (n+j+t) := by
  induction k generalizing t x n j w a m u with
  | zero => omega
  | succ k ih =>
    rw [scan.eq_def,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at c
    obtain ⟨⟨⟨g,d⟩,y⟩,p⟩ := c
    cases t with
    | zero =>
      rintro ⟨b,d,e⟩
      exact rejected f h (y b d) e
    | succ t =>
      rw [show t+1=1+t by omega,steps_add,show n+j+(1+t)=n+(j+1)+t by omega]
      cases m with
      | zero =>
        have r := Horizon.loose a
        have q := ih (Horizon.tail f (by omega)) (by trivial : Seen (push x) _ 0 0) p
          (show t<k by omega)
        rw [show n+trim a+(j+1-trim a)+t=n+(j+1)+t by omega] at q
        exact q
      | succ m =>
        rw [Horizon.Seen] at h
        have z := Horizon.forward f (by omega)
        rw [h.1] at z
        exact ih z h.2 p (show t<k by omega)

end Field.Pair.Prime.SixPulse.Command.Monitor

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
