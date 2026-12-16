import Rule30.QueueDialCollisionWave

namespace Rule30.Copper.Spare
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Dial.Collision (Wire)
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (live state)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)
open GuardFork (Socket)
open Dart (Ray)
set_option maxRecDepth 4096
set_option Elab.async false
variable (q : Socket) (v : Word)

/-! Reserve a low guard immediately east of the receiving rank.
The carrier is calibrated on the empty tape, independently of
the source input. Its pulse is active on a low head. -/
def point := q.clock.tap q.command

theorem below : point q<0 := by
  apply Int.lt_of_not_ge
  intro h
  exact (q.clock.change q.command).1 (q.clock.fixed _ _ h)

def base : Ray where
  x := Copper.place q.base (point q)
  period := q.period*2^q.command
  flip := by
    have h := Atlas.shiftFlip (q.clock.change q.command) (point q)
    change Rightmost _ _ (point q-point q) at h
    rw [Int.sub_self] at h
    exact h

def pitch := Dart.distance (base q) false
def carrier := Atlas.extend (base q) false
def height : Int := ↑(pitch q)-point q

theorem tall : 1<height q := by
  have h : 0<pitch q := (Dart.range _ _).1
  have := below q
  unfold height;omega

theorem speed : (carrier q).period=q.period*2^(q.command+1) := by
  change q.period*2^q.command+q.period*2^q.command=_
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem gap (i : Int) (h : i≤↑(pitch q)) : (carrier q).x i=false := by
  change Dart.lane (base q) false (0-↑(pitch q)+i)=false
  rw [Dart.lane,if_neg (by omega)]
  simp

theorem roof (i : Int) (h : height q≤i) : (carrier q).x i=q.base (i-height q) := by
  have := below q
  unfold height at *
  change Dart.lane (base q) false (0-↑(pitch q)+i)=_
  rw [Dart.lane,if_pos (by omega)]
  change q.base (point q+(0-↑(pitch q)+i))=_
  congr 1;omega

def cycles := (age 0 v+q.elapsed)-5*2^q.command
def count := q.period*cycles q v
def actual := frame (carrier q).x (count q v)

theorem high (i : Int) (l : height q≤i) : actual q v i=q.base (i-height q) := by
  have u (j : Int) (m : height q≤j) :
      (carrier q).x j=Copper.place q.base (-height q) j := by
    rw [roof q _ m,Copper.place,show -height q+j=j-height q by omega]
  rw [actual,Ruler.same u _ _ l,Atlas.shiftFrame,show -height q+i=i-height q by omega]
  exact q.clock.fixed _ _ (show 0≤i-height q by omega)

theorem period : Rightmost (frame (actual q v) (q.period*2^(q.command+1))) (actual q v) 0 := by
  have g := Ruler.front (carrier q).flip (count q v)
  rw [←Ruler.add,Nat.add_comm,Ruler.add,speed] at g
  exact g

end Rule30.Copper.Spare
