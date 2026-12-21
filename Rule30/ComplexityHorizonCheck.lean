import Rule30.ComplexityHorizonWindow

/-! Check an active field by ticking whole rows as natural numbers.
After the specified prefix is gone, discard one or two low rays per
tick. No assumption is made about any further trits. -/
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

def closing : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k+1, l, z, y =>
    let d := trim z
    decide (2≤l) && agrees l z y && closing k (l-d) (nex z 0 >>> d) (y >>> 2)

def check (w a m u r b : Nat) : Bool :=
  match m with
  | 0 => closing r w a b
  | k+1 => agrees w a b && check w (masked w a (u%4)) k (u >>> 2) r (b >>> 2)

theorem open_end (h : Window x n w a.testBit) (ok : closing t w a b=true) :
    Seen x (n+w) t b := by
  induction t generalizing x n w a b with
  | zero => trivial
  | succ t ih =>
    simp only [closing,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [Seen]
    refine ⟨head h ok.1.1 ok.1.2,?_⟩
    have r := ih (tail h ok.1.1) ok.2
    rw [show n+trim a+(w-trim a)=n+w by have := loose a;omega] at r
    exact r

theorem checked {m u : Nat} (l : 2≤w) (h : Window x n w a.testBit)
    (p : Seen x n m u) (ok : check w a m u t b=true) :
    Seen x (n+w) (m+t) b := by
  induction m generalizing x a u b with
  | zero =>
    rw [Nat.zero_add];exact open_end h ok
  | succ m ih =>
    rw [Seen] at p
    rw [check,Bool.and_eq_true] at ok
    rw [show m+1+t=m+t+1 by omega,Seen]
    refine ⟨head h l ok.1,?_⟩
    have g := forward h l
    rw [p.1] at g
    exact ih g p.2 ok.2

end Horizon
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
