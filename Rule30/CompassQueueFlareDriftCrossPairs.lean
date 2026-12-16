import Rule30.CompassQueueFlareDriftCrossPass

/-! Rotating a block in phase zero keeps every pair. In phase one, every pair writes a single zero. The first sweep brings the two marks together. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}

theorem rotate (n : Nat) : Pass false (pairs n) false (pairs n) := by
  induction n with
  | zero => exact emptyPass _
  | succ n ih =>
    have g : Pass false [false,true] false [false,true] :=
      (bitPass false false).thenPass (bitPass true true)
    exact g.thenPass ih

theorem collapse (n : Nat) : Pass true (pairs n) true (zeros n) := by
  induction n with
  | zero => exact emptyPass _
  | succ n ih =>
    have g : Pass true [false,true] true [false] :=
      (bitPass true false).thenPass (bitPass false true)
    exact g.thenPass ih

theorem removeEven (a : Bool) (n : Nat) : Pass a (zeros (2*n)) a [] := by
  induction n with
  | zero => exact emptyPass _
  | succ n ih =>
    have g : Pass a [false,false] a [] := by
      cases a
      · exact (bitPass false false).thenPass (bitPass true false)
      exact (bitPass true false).thenPass (bitPass false false)
    rw [show 2*(n+1)=2*n+1+1 by omega]
    exact g.thenPass ih

theorem removeOdd (a : Bool) (n : Nat) : Pass a (zeros (2*n+1)) (!a) [] :=
  (bitPass a false).thenPass (removeEven (!a) n)

theorem zeroSize (n : Nat) : (zeros n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeros,List.length_cons,ih]

def block (b : Bool) : Word := if b then [false,true,true,true] else [true,false,false,true]
def input (r s t : Nat) (a b : Bool) :=
  pairs r ++ [true,a] ++ pairs (2*s) ++ block b ++ pairs t
def gap (s : Nat) (a b : Bool) := 2*s+a.toNat+b.toNat
def woven (r k t : Nat) :=
  pairs r ++ [false] ++ pairs k ++ [false] ++ pairs (t+1)
def folded (r k t : Nat) := pairs r ++ zeros k ++ pairs (t+1)

theorem blockSize (b : Bool) : (block b).length=4 := by cases b <;> decide

theorem size (r s t : Nat) (a b : Bool) :
    (input r s t a b).length=2*r+4*s+2*t+6 := by
  simp only [input,List.length_append,Scan.pairs_length,blockSize,List.length_cons,List.length_nil]
  omega

theorem wovenSize (r k t : Nat) : (woven r k t).length=2*r+2*k+2*t+4 := by
  simp only [woven,List.length_append,Scan.pairs_length,List.length_cons,List.length_nil]
  omega

theorem one (a : Bool) : Pass false [true,a] false ([false]++pairs a.toNat) := by
  cases a
  · exact (bitPass false true).thenPass (bitPass true false)
  exact (bitPass false true).thenPass (bitPass true true)

theorem two (b : Bool) :
    Pass false (block b) false (pairs b.toNat ++ [false] ++ pairs 1) := by
  cases b
  · exact (one false).thenPass (rotate 1)
  exact (rotate 1).thenPass (one true)

theorem firstPass (r s t : Nat) (a b : Bool) :
    Pass false (input r s t a b) false (woven r (gap s a b) t) := by
  have z := ((((rotate r).thenPass (one a)).thenPass (rotate (2*s))).thenPass
    (two b)).thenPass (rotate t)
  unfold input woven gap
  rw [show 2*s+a.toNat+b.toNat=a.toNat+2*s+b.toNat by omega,←pairsJoin,←pairsJoin,
    show t+1=1+t by omega,←pairsJoin]
  simp only [List.append_assoc] at z ⊢
  exact z

theorem secondPass (r k t : Nat) :
    Pass false (woven r k t) false (folded r k t) := by
  have z := ((((rotate r).thenPass (bitPass false false)).thenPass (collapse k)).thenPass
    (bitPass true false)).thenPass (rotate (t+1))
  simpa only [woven,folded,Bool.false_eq_true,if_false,List.append_nil] using z

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
