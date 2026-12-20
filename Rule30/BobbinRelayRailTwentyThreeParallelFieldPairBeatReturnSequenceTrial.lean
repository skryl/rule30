import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturnSequenceBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A separate intervention test reassigns a single cell on an ordinary Rule 30 row and then restarts the ordinary update. All later stage markers respond exactly as if the next stage had received the assigned value.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

namespace Return
open Link

variable {x s : Tape} {n i j k : Nat} {a b c z : Bool}

namespace Sequence

def change (x : Tape) (t r : Nat) (z : Bool) : Row :=
  fun p => if p=(t:Int)-↑r then z else Rule30.run (row x) t p

theorem changed (x : Tape) (t r d : Nat) (z : Bool) (p : Int) :
    Rule30.run (change x t r z) d (↑t+p)=
      Rule30.run (row (RingScan.replace (steps x t) r z)) d p := by
  induction d generalizing p with
  | zero =>
    rw [Rule30.run,Rule30.run,change,RingScan.row]
    by_cases l : p>0
    · rw [if_pos l,if_neg (by omega)]
      have e := Cascade.ahead _ _ (RingScan.blank x) t (-p) (by omega)
      simpa only [Cascade.frame,Int.zero_add,show (↑t- -p:Int)=↑t+p by omega] using e
    rw [if_neg l,RingScan.replace,←run_eq,atTime,Cascade.frame,Int.zero_add]
    simp only [show (↑t+p=(t:Int)-↑r) ↔ (-p).toNat=r by omega,
      show (↑t-↑(-p).toNat:Int)=↑t+p by omega]
  | succ d ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,Int.add_sub_assoc,
      Int.add_assoc,ih,ih,ih]

theorem effect (u v w : List Action) (a : Action) (h z : Bool) :
    let x := board (u++a::(v++w)) h
    let t := ticks u+(96*a.date+21)
    let d := 171+ticks v+6
    let r := a.cut (extent u)+23
    let k := extent (u++a::v)-1
    Rule30.run (change x t r z) d (↑t+(↑d-↑k))=output v z := by
  obtain ⟨f,d⟩ := atCut u (a::(v++w)) h
  rw [stock,append,←stock] at d
  have e := through a v (by unfold extent;omega) f d z
  dsimp only at e ⊢
  rw [changed]
  have q := limit (k:=extent (u++a::(v++w)))
    (x:=RingScan.replace (steps (board (u++a::(v++w)) h) (ticks u+(96*a.date+21)))
      (a.cut (extent u)+23) z)
    (y:=RingScan.replace (steps (raw (u++a::(v++w)) h) (ticks u+(96*a.date+21)))
      (a.cut (extent u)+23) z)
    (fun j l => by rw [RingScan.replace,RingScan.replace,crop _ _ _ j l])
    (171+ticks v+6) (extent (u++a::v)-1) (by
      unfold extent
      rw [joined,joined,size,size,joined]
      omega)
  rw [←steps_add _ (ticks u) (96*a.date+21),
    ←show extent (u++a::v)=extent u+size (a::v) by rw [extent,extent,joined,Nat.add_assoc]] at e
  rw [←run_eq] at q
  simp only [atTime,Cascade.frame,Int.zero_add] at q
  exact q.trans e

end Sequence

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
