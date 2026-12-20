import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatStock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A computed full-adder carry selects the duration. At one common visit the gate has the carried bit as its control on both branches, independent of how many preceding visits are chosen.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

variable {x s : Tape} {n i j m : Nat} {h u v b d c : Bool}

def route (m : Nat) (u v : Bool) :=
  record u v ++ copies Wake.gain (8*m) ++ record false false ++ copies Select.finish 2
def port (m : Nat) := 1448+1216*m
def test (m : Nat) := 10+8*m
def duration (m : Nat) (g : Bool) := test m+(if g then 0 else m)
def machine (m : Nat) (h u v b d c : Bool) (s : Tape) := init h (route m u v) b d c s

theorem size (m : Nat) (u v : Bool) : 16+width (route m u v)=port m := by
  rw [route,count,count,count,cost,cost,(spans _ _).2.2.2,(spans _ _).2.2.2,
    show width Wake.gain=152 by rfl,show width Select.finish=56 by rfl,port]
  omega

theorem transfer (m : Nat) (h u v : Bool) : Works (register h) (register false)
    (route m u v) (8*duration m (Parallel.carry h u v)) := by
  let g := Parallel.carry h u v
  have f : Works (register g) (register false) (record false false) 37 := by
    have z : Works (register g) (register (Parallel.carry g false false)) (record false false) 37 :=
      Field.advance g false false
    rw [show Parallel.carry g false false=false by cases g <;> rfl] at z
    exact @z
  have k : 8*duration m g=37+(8+(!g).toNat)*(8*m)+37+3*2 := by
    cases g <;> simp [duration,test] <;> omega
  rw [show Parallel.carry h u v=g from rfl,k]
  intro x s n
  exact Works.follow (Works.follow (Works.follow (Field.advance h u v)
    (repeated (Wake.gainWord g) (8*m))) f) (repeated (Machine.Finite.idle false) 2)

theorem overlap (m : Nat) (h u v b d c : Bool) (s : Tape) :
    State (machine m h u v b d c s) (port m) (duration m (Parallel.carry h u v)) b d c := by
  have f := mounted (s:=s) (b:=b) (d:=d) (c:=c) (transfer m h u v)
  rw [size] at f
  exact f

theorem stored (m : Nat) (h u v b d c : Bool) (s : Tape) :
    steps (machine m h u v b d c s) 450 675=Parallel.carry h u v := by
  let z := prefixTape (copies Wake.gain (8*m))
    (prefixTape (record false false) (prefixTape (copies Select.finish 2) (board b d c s)))
  have w : machine m h u v b d c s=Machine.Fixed.supply 0 h (prefixTape (record u v) z) := by
    rw [machine,init,route,Field.pack,Field.pack,Field.pack]
  rw [w]
  obtain ⟨a,l⟩ := Machine.Fixed.start 0 h (prefixTape (record u v) z)
  have f := (elapsed (Field.advance h u v) (by decide) a l).mark
  rw [(spans _ _).2.2.2] at f
  rw [show 450=444+6 by decide,steps_add]
  exact Field.stored (n:=675) f

theorem active (m : Nat) (g : Bool) (l : 0<m) :
    decide (test m<duration m g)=(!g) := by
  cases g <;> simp [duration,l]

theorem branch (l : 0<m) (h u v b d c : Bool) (s : Tape) :
    let x := machine m h u v b d c s
    let g := steps x 450 675
    let t := 96*test m+18
    steps x t (port m+20)=(!g) ∧
    Output (steps x (t+3)) (port m+20) (!g) b d c := by
  have f := (overlap m h u v b d c s).gate (by unfold port;omega)
    (j:=test m) (by unfold duration;omega)
  dsimp only at f
  rw [active m _ l] at f
  dsimp only
  rw [stored]
  exact f

theorem selected (l : 0<m) (h u v b c : Bool) (s : Tape) :
    let x := machine m h u v b false c s
    let t := 96*test m+21
    steps x t (port m+23)=(c ^^ (b && Parallel.carry h u v)) := by
  have f := (branch l h u v b false c s).2.2.2.2
  rw [stored,answer,Bool.xor_false,Bool.not_not] at f
  exact f

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
