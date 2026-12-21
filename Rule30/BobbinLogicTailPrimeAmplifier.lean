import Rule30.BobbinLogicTailPrimeWeightTrigger

/-!
A short passive terminal for the five-register machine. The first
six tiles reduce its label to one of two nine-or-fewer-trit markers.
Each pair of tiles 33 preserves the marker and adds either five or six
pulses. The last four A tiles restore a common false carry.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Amplifier
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def test (i : Fin 5) := decide (i=2)
def label (b : Bool) := digits (if b then "200121202" else "20020200")
def front : List Tile := [0,0,4,2,3,3]
def pair : List Tile := [3,3]
def back : List Tile := [0,0,0,0]

private def arm0 : List Hop := [
    ⟨1,[],digits "200121"⟩,
    ⟨1,[],digits "20202"⟩,
    ⟨3,[(14,digits "2212012122012221"), (14,digits "121212020200121212020200122"), (14,digits "0122012212000122012212000122012212002")],digits "200212200"⟩,
    ⟨2,[(14,digits "221201212201221200")],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "1212120202001212120202001220")],digits "1222"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩]

private def arm1 : List Hop := [
    ⟨1,[],digits "20020202"⟩,
    ⟨1,[],digits "202122"⟩,
    ⟨3,[(14,digits "2212012122012221"), (14,digits "121212020200121212020200122"), (14,digits "0122012212000122012212000122012212002")],digits "200212200"⟩,
    ⟨2,[(14,digits "221201212201221200")],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "1212120202001212120202001220")],digits "1222"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩]

private def arm2 : List Hop := [
    ⟨0,[],digits "200212201221"⟩,
    ⟨1,[],digits "200212200"⟩,
    ⟨4,[(14,digits "2212012122012212002"), (14,digits "121212020200121212020200121201"), (14,digits "012201221200012201221200012201221200012120")],digits "1222"⟩,
    ⟨1,[(14,digits "2212012121202")],digits "200212200021"⟩,
    ⟨3,[(14,digits "2212012122012212002021"), (14,digits "1212120202001212120202001212012202")],digits "2001220122"⟩,
    ⟨3,[(14,digits "22120121220122120000"), (14,digits "12121202020012121202020012120121")],digits "200121202"⟩]

private def arm3 : List Hop := [
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨3,[(14,digits "221201212120"), (14,digits "1212120202001212121221"), (14,digits "012201221200012201221200012200121")],digits "2001220"⟩,
    ⟨2,[(14,digits "221201212201221200")],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "1212120202001212120202001220")],digits "1222"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩]

private def arm4 : List Hop := [
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨3,[(14,digits "221201212120"), (14,digits "1212120202001212121221"), (14,digits "012201221200012201221200012200121")],digits "2001220"⟩,
    ⟨2,[(14,digits "221201212201221200")],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "1212120202001212120202001220")],digits "1222"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩]

private def loop0 : List Hop := [
    ⟨3,[(14,digits "22120121220122021"), (14,digits "1212120202001212120202001220")],digits "1222"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩]

private def out0 : List Hop := [
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private def loop1 : List Hop := [
    ⟨3,[(14,digits "2212012122012212121"), (14,digits "12121202020012121202020012120121")],digits "20012120"⟩,
    ⟨3,[(14,digits "2212012122012212121"), (14,digits "12121202020012121202020012120121")],digits "200121202"⟩]

private def out1 : List Hop := [
    ⟨1,[],digits "2020202"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

theorem front_ok (i : Fin 5) :
    Trio.Panel (pattern i) (label (test i)) (tape front) 220 12 := by
  match i with
  | 0 =>
    have h : valid (label (test 0)) (pattern 0) front arm0=true := by decide +kernel
    exact verify h
  | 1 =>
    have h : valid (label (test 1)) (pattern 1) front arm1=true := by decide +kernel
    exact verify h
  | 2 =>
    have h : valid (label (test 2)) (pattern 2) front arm2=true := by decide +kernel
    exact verify h
  | 3 =>
    have h : valid (label (test 3)) (pattern 3) front arm3=true := by decide +kernel
    exact verify h
  | 4 =>
    have h : valid (label (test 4)) (pattern 4) front arm4=true := by decide +kernel
    exact verify h

theorem pair_ok (b : Bool) :
    Trio.Panel (label b) (label b) (tape pair) 96 (5+b.toNat) := by
  cases b
  · have h : valid (label false) (label false) pair loop0=true := by decide +kernel
    exact verify h
  · have h : valid (label true) (label true) pair loop1=true := by decide +kernel
    exact verify h

theorem back_ok (b : Bool) :
    Trio.Panel (label b) (register false) (tape back) 56 3 := by
  cases b
  · have h : valid (register false) (label false) back out0=true := by decide +kernel
    exact verify h
  · have h : valid (register false) (label true) back out1=true := by decide +kernel
    exact verify h

def suffix : Nat → List Tile
  | 0 => back
  | d+1 => pair ++ suffix d

def chain (d : Nat) := front ++ suffix d
def gain (d : Nat) (i : Fin 5) := 15+5*d+d*(test i).toNat
def length (d : Nat) := 276+96*d

theorem suffix_ok (b : Bool) (d : Nat) :
    Trio.Panel (label b) (register false) (tape (suffix d)) (56+96*d)
      (3+5*d+d*b.toNat) := by
  induction d with
  | zero => simpa [suffix] using back_ok b
  | succ d ih =>
    have g := (pair_ok b).follow ih
    have p : tape (pair ++ suffix d) = fun s => tape pair (tape (suffix d) s) := by
      funext s;exact tape_append _ _ _
    rw [suffix,p,Nat.succ_mul d,
      show 56+96*(d+1)=96+(56+96*d) by omega,
      show 3+5*(d+1)+(d*b.toNat+b.toNat)=5+b.toNat+(3+5*d+d*b.toNat) by omega]
    exact g

theorem panel (d : Nat) (i : Fin 5) :
    Trio.Panel (pattern i) (register false) (tape (chain d)) (length d) (gain d i) := by
  have p : tape (chain d) = fun s => tape front (tape (suffix d) s) := by
    funext s;exact tape_append _ _ _
  rw [p,show length d=220+(56+96*d) by unfold length;omega,
    show gain d i=12+(3+5*d+d*(test i).toNat) by unfold gain;omega]
  exact (front_ok i).follow (suffix_ok _ d)

variable {x s : Tape} {n k : Nat} {i : Fin 5}

theorem release (d : Nat) (hn : 2≤n) (h : Weight.State x n k i)
    (a : drop x n=tape (chain d) s) :
    Running x (n+length d) (k+gain d i) false ∧ drop x (n+length d)=s := by
  have g := panel d i
  obtain ⟨p,q⟩ := Weight.cross g hn h a
  exact ⟨⟨p,q⟩,g.after a⟩

/-- Return to the same five-state interface, with a cleared label and
the increment encoded in the pulse population. -/
theorem store (d : Nat) (hn : 2≤n) (h : Weight.State x n k i)
    (a : drop x n=tape (chain d ++ Weight.Six.front) s) :
    Weight.State x (n+(344+96*d)) (k+19+5*d+d*(test i).toNat) 4 ∧
      drop x (n+(344+96*d))=s := by
  rw [tape_append] at a
  have g := (panel d i).follow Weight.Six.begin_ok
  obtain ⟨p,q⟩ := Weight.cross g hn h a
  rw [show 344+96*d=length d+68 by unfold length;omega,
      show k+19+5*d+d*(test i).toNat=k+(gain d i+4) by unfold gain;omega]
  exact ⟨⟨p,q⟩,g.after a⟩

end Field.Pair.Prime.Amplifier
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
