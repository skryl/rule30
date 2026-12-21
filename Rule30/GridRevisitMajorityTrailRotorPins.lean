import Rule30.GridRevisitMajorityTrailRotorStock
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicPrefix

/-!
Both rotating commands have a bare physical operand. Replacing any one operand changes exactly the corresponding ray after the common eight-tick preparation.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}


namespace Rotor
variable {p : Field.Pair.Bits} {q : Triple}
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

open Ripple (history)
open Field.Pair.Trio


def pin : Bool → List Tile
  | false => [2]
  | true => [1,0]

theorem pinWord (z : Bool) (s : Tape) : tape (pin z) s=Write.load (!z) s := by
  have w : span (pin z)=34 := by cases z <;> rfl
  have small (j : Fin 34) : tape (pin z) empty j.val=(Write.code (!z)).testBit j.val := by
    cases z <;> decide +revert +kernel
  funext j
  by_cases g : j<34
  · rw [Field.Pair.Prime.early _ _ empty _ (by omega),Write.load,Rec.concat,if_pos g]
    exact small ⟨j,g⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 34≤j)
  have e := congrFun (Field.Pair.Prime.tail (pin z) s) r
  rw [drop,w] at e
  rw [e,Write.load,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]

def frame : Bool → List Tile
  | false => [1,0,4,1,0,2]
  | true => [0,3,3,1,4,3,3,2,2,4,0,2]

def command (feedback z : Bool) : Command := if feedback then .check z else .plain z

theorem commandCode (a z : Bool) : (command a z).code=frame a ++ pin z := by
  cases a <;> cases z <;> rfl

theorem layout_append (u v : List Command) : layout (u++v)=layout u++layout v := by
  induction u with
  | nil => rfl
  | cons c u t => rw [List.cons_append,layout,t,layout,List.append_assoc]

def cut (u : List Command) := 72+span (layout u)
def inputRay (u : List Command) (a : Bool) := cut u+span (frame a)+17
def raw (v : List Command) := Logic.init (tape (layout v) stock)
def seed (v : List Command) := steps (raw v) 8

theorem length_pin (u v : List Command) (a z : Bool) :
    cut (u++command a z::v)=inputRay u a+17+span (layout v) := by
  rw [cut,layout_append,layout,commandCode,span_append,span_append,span_append]
  have hh : span (pin z)=34 := by cases z <;> rfl
  unfold inputRay cut
  omega

theorem literal (u v : List Command) (a z alt : Bool) :
    seed (u++command a z::v)=RingScan.replace (seed (u++command a alt::v)) (inputRay u a) z := by
  let w := layout u ++ frame a
  have p : Logic.Prefix (tape w) (span w) :=
    ⟨Field.Pair.Prime.tail _,Field.Pair.Prime.early _⟩
  have t := Logic.boot.thenDo p
  have e (b : Bool) :
      raw (u++command a b::v)=Logic.init (tape w (Write.load (!b) (tape (layout v) stock))) := by
    rw [raw,layout_append,layout,commandCode,tape_append,tape_append,tape_append,pinWord]
    unfold w; rw [tape_append]
  have m : inputRay u a=72+span w+17 := by
    unfold inputRay cut w
    rw [span_append,Nat.add_assoc 72]
  rw [seed,seed,e,e,m]
  exact Field.Pair.Trio.one (by omega) (t.endAt _) (t.same _ _) (t.endAt _)

theorem operand (u v : List Command) (a z : Bool) :
    seed (u++command a z::v) (inputRay u a)=z := by
  rw [literal _ _ _ _ false,RingScan.replace,if_pos rfl]

theorem remainder (u v : List Command) :
    drop (raw (u++v)) (cut u)=tape (layout v) stock := by
  rw [raw,layout_append,tape_append,cut,Rec.split,(Logic.initRun _).2,Field.Pair.Prime.tail]

end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
