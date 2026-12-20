import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeMask

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A single selector chooses between preserving the delay and
clearing it into a zero flag. Both literal programs share the
same western continuation, which can be completely arbitrary.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

def mode (test : Bool) (s : Tape) :=
  let t := prefixTape plate (reserve 5 s)
  if test then flip t else t

theorem sameTail (s : Tape) (l : 34≤j) : mode true s j=mode false s j :=
  short l _

variable {test : Bool}

theorem use (hn : 2≤n) (h : Running x n i true) (d : drop x n=mode test s) :
    steps x 9 n=((i==0) ^^ test) ∧
    Running (steps x 60) (n+90) (if test then 0 else i) (test && (i==0)) ∧
    drop (steps x 60) (n+90)=s := by
  cases test with
  | false =>
    change drop x n=prefixTape plate (reserve 5 s) at d
    have g := ordinary hn h d
    rw [reserve,Repeat.packed] at g
    rw [Bool.xor_false]
    exact ⟨pin h d,g⟩
  | true =>
    let y := Rec.concat x n (mode false s)
    have a : ∀j<n,y j=x j := fun _ l => if_pos l
    have e : drop y n=prefixTape plate (reserve 5 s) := Rec.tail _ _ _
    have p := Machine.Fixed.localState hn h (fun j l => (a j l).symm)
    have r := concentrate hn p a e d
    have g := altered (z:=(i==0)) hn (headTrace p) e
    rw [reserve,Repeat.packed] at g
    rw [show 60=9+51 by decide,steps_add,r,Bool.xor_true,Bool.true_and]
    exact ⟨by rw [set,RingScan.replace,if_pos rfl],g⟩

theorem profile (hn : 2≤n) (h : Running x n i true) (d : drop x n=mode false s)
    (a : ∀j<n,x j=y j) (e : drop y n=mode true s) :
    steps y 9=RingScan.replace (steps x 9) n (!steps x 9 n) := by
  rw [(use hn h d).1,Bool.xor_false]
  exact concentrate (s:=reserve 5 s) hn h a d e

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
