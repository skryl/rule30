import Rule30.GridRevisitPhasePins

/-!
The next input arrives immediately west of the moving state.
Through the previous tick, the pair that drives the western
region has the same raw values on both branches.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Xor
open HiddenFollow.Phase
open HiddenTile.Cascade (change)
open TagRelay.Sixteen
open Plan.Packed (update)
open Packet (evolve)

def width := 893
def age (d : Bool) := 653-Tap.delay d
def tone (t : Nat) := (0x3b3636c395b336396 >>> (2*(t%34)))%4
def patch (q : Nat) (x : Bool) := change q 834 x
def target (d x : Bool) := Tap.out (!(d ^^ x))
def duration (d x : Bool) := 605+(target d x).phase

def trace : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | t+1, k, a => decide (a%4=tone k) && trace t (k+1) (update 1 a)

def before (d : Bool) (q cert : Nat) :=
  let s := Tap.out d
  let m := span true+s.width
  let a := HiddenFollow.Phase.seed s true
  Ending.check width q (age d) m a 0xffffffffffffffff cert &&
  Ending.check (width-835) (q >>> 835) (age d) (m-835) (a >>> 835)
    0xffffffffffffffff cert &&
  trace (age d) (1123+Tap.delay d) (a >>> 835) &&
  decide (q.testBit 834=false ∧ q.testBit 835=(!d))

def after (d x : Bool) (q cert : Nat) :=
  let s := target d x
  let a := patch q x
  clear (duration d x) 1197 a &&
  Ending.check s.width s.code (duration d x) width a 0xffffffffffffffff cert

theorem traced {n k a t : Nat} (h : trace n k a=true) (l : t<n) :
    evolve a t%4=tone (k+t) := by
  induction n generalizing k a t with
  | zero => omega
  | succ n ih =>
    rw [trace,Bool.and_eq_true,decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t =>
      rw [evolve,show k+(t+1)=k+1+t by omega]
      exact ih h.2 (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Xor
