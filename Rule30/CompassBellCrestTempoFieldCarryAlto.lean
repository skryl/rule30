import Rule30.CompassBellCrestTempoFieldCarryTrillGrowth
import Rule30.HiddenTileMastClock

/-! A fixed terminal spacer and a period-728 western wall. The whole eastern payload comes directly from the last occupied Choral pair. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def spacer : Nat := 0x474837
def wall (i : Int) := if i<0 then Mast.west 8 (-1-i).toNat else spacer.testBit i.toNat
def terminal : Row := view wall 25

def payload (a : Bool) := if a then
  88997336379127518798011633728885117108773742098888716026323602592697930018919
  else 112548387762810052353006751886384485248050803298372389201963122952515992945670

def joined (a : Bool) := 2^25*payload a+spacer
def Entry (x : Row) (a : Bool) := Mast.West x 8 ∧ Acorn.Reads x 281 (joined a)

set_option exponentiation.threshold 24000 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
theorem supplied (a : Bool) : Choral.upper a false%2^256=payload a := by
  cases a <;> decide +kernel

variable {x : Row} {a : Bool}

theorem ordered (x : Row) : Recur.exitAt (Choral.depart x)=Recur.out x := by
  funext i
  rw [Recur.exitAt,Choral.depart,Fir.view_run,←run_add,Recur.out,view,view,view]
  congr 1;omega

theorem payloadAt (h : LeftEq x (Choral.cover false terminal)) :
    Strip (Recur.out x) 0 256 (payload (x 0)) := by
  obtain ⟨p,q,s⟩ := Choral.primed h
  rw [←q] at s
  have v := Choral.guard p s
  rw [q,ordered] at v
  have l := (Choral.enough (x 0) false).1
  intro i u
  rw [←supplied,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]
  exact v _ (by omega)

theorem entrance (h : LeftEq x (Choral.cover false terminal)) :
    Entry (view (Recur.out x) (-25)) (x 0) := by
  have p := (Choral.emitted h).1
  have q (i : Int) (l : i<25) : view (Recur.out x) (-25) i=wall i := by
    rw [view,p _ (by omega),terminal,view,show 25+(-25+i)=i by omega]
  constructor
  · intro n
    rw [q _ (by omega),wall,if_pos (by omega),show (-1-(-1-↑n):Int).toNat=n by omega]
  intro i l
  by_cases b : i<25
  · rw [q _ (by omega),wall,if_neg (by omega),show (↑i:Int).toNat=i by omega]
    have j : joined (x 0)%2^25=spacer := by cases x 0 <;> decide
    have v := congrArg (fun w : Nat => w.testBit i) j
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and] using v.symm
  rw [view,show (-25:Int)+↑i=0+↑(i-25:Nat) by omega,(payloadAt h) _ (by omega)]
  have j : joined (x 0)>>>25=payload (x 0) := by cases x 0 <;> decide
  rw [←j,Nat.testBit_shiftRight,show 25+(i-25)=i by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
