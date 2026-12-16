import Rule30.CompassQueueFlareDriftCrossTrack

/-! Two separated raw letters. Both first sweeps are exact and the long central string writes one fresh zero per pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}

def left (a : Bool) : Word := [true,a,true,true,true,false]
def right (b : Bool) : Word := [b,true,true,true,true,true]
def tape (n : Nat) (a b : Bool) := left a ++ pairs (2*n) ++ right b
def pair01 : Word := [false,true]
def leftOut (a : Bool) := [false] ++ pairs a.toNat ++ [false] ++ pair01 ++ [false]
def rightOut (b : Bool) := zeros b.toNat ++ pair01 ++ [false] ++ pair01 ++ [false] ++ pair01
def stem (a : Bool) := zeros a.toNat ++ pair01
def tail (b : Bool) := if b then pair01 ++ [false] ++ pair01 else [false] ++ pair01 ++ [false]
def woven (n : Nat) (a b : Bool) := leftOut a ++ pairs (2*n) ++ rightOut b
def folded (n : Nat) (a b : Bool) := stem a ++ zeros (2*n) ++ tail b
def highBit (a b : Bool) := !(a ^^ b)
def emitted (a b : Bool) := if highBit a b then [false] else pair01

theorem length (n : Nat) (a b : Bool) : (tape n a b).length=12+4*n := by
  simp only [tape,left,right,List.length_append,List.length_cons,List.length_nil,Scan.pairs_length]
  omega

theorem leftPass (a : Bool) : Pass false (left a) false (leftOut a) := by
  have e := ((Cross.one a).thenPass (Cross.one true)).thenPass (Cross.one false)
  cases a <;> exact e

theorem rightPass (b : Bool) : Pass false (right b) false (rightOut b) := by
  have h : Pass false [b,true] false (zeros b.toNat ++ pair01) := by
    cases b
    · exact rotate 1
    exact Cross.one true
  have e := (h.thenPass (Cross.one true)).thenPass (Cross.one true)
  cases b <;> exact e

theorem first (n : Nat) (a b : Bool) : Pass false (tape n a b) false (woven n a b) :=
  ((leftPass a).thenPass (rotate (2*n))).thenPass (rightPass b)

theorem stemPass (a : Bool) : Pass false (leftOut a) true (stem a) := by
  have e := ((((bitPass false false).thenPass (collapse a.toNat)).thenPass
    (bitPass true false)).thenPass (rotate 1)).thenPass (bitPass false false)
  cases a <;> exact e

theorem tailPass (b : Bool) : Pass true (rightOut b) (!b) (tail b) := by
  cases b
  · exact ((((collapse 1).thenPass (bitPass true false)).thenPass (rotate 1)).thenPass
      (bitPass false false)).thenPass (collapse 1)
  exact (((((bitPass true false).thenPass (rotate 1)).thenPass (bitPass false false)).thenPass
    (collapse 1)).thenPass (bitPass true false)).thenPass (rotate 1)

theorem second (n : Nat) (a b : Bool) : Pass false (woven n a b) (!b) (folded n a b) :=
  ((stemPass a).thenPass (collapse (2*n))).thenPass (tailPass b)

theorem secondSize (n : Nat) (a b : Bool) :
    (woven n a b).length=13+2*a.toNat+4*n+b.toNat := by
  simp only [woven,leftOut,rightOut,pair01,List.length_append,Scan.pairs_length,zeroSize,
    List.length_cons,List.length_nil]
  omega

theorem thirdStart (a b : Bool) : Pass (!b) (stem a) (highBit a b) (emitted a b) := by
  cases a <;> cases b
  · exact collapse 1
  · exact rotate 1
  · exact (bitPass true false).thenPass (rotate 1)
  exact (bitPass false false).thenPass (collapse 1)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
