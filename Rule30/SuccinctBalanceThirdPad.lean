import Rule30.SuccinctBalanceAdder

/-! One more quiet field before the fourth instruction. The
additional field extends the certified active trace from 56 to
79 ticks. It leaves the incoming count and every later instruction
intact. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Triple
open Rearm (Machine West)
attribute [local irreducible] Rule30.run
set_option maxHeartbeats 5400000

def spare (s : RingScan.Tape) :=
  Rearm.prep (Carrier29.word false 0) 715 (Rearm.carrier 5 488) s

variable {s t : RingScan.Tape} {x : Row} {n m k r : Nat}

theorem localPad (e : Agree s t m) : Agree (spare s) (spare t) (715+m) :=
  e.prep _ _ _

theorem fixedPad (h : roll 0 s=s) : roll 0 (spare s)=spare s := by
  rw [spare,rollPrep firstPass (by decide),h]

theorem safePad (h : Safe 0 s r) : Safe 0 (spare s) (715+r) :=
  h.tile firstPass (by decide) firstSafe (by decide)

theorem crossPad (s : RingScan.Tape) : Crossing (spare s) s 715 488 :=
  Crossing.tile firstPass (by decide) _

theorem advancePad (a : Machine x n k (spare s)) :
    Machine (frame x 488) (n+715) k s ∧
    Shows (frame x (488+29*k)) (n+715) (Rim.stage 1) := by
  have z : Carrier29.Slot x n false 0 := fun i h => Rearm.initial a.west i h
  have g := a.live.next a.space z
  rw [show Carrier29.charge false=488 by decide,Nat.add_comm (29*k)] at g
  have f := Rim.amplify (i:=0) (r:=1) a.space a.live.active
    (a.live.packed (v:=[false]) ⟨z,trivial⟩) (by decide)
  rw [←Ruler.add,Nat.add_comm (29*k)] at f
  exact ⟨Rearm.common (by omega) g (Rearm.farther a.west),f⟩

theorem boostedPad (a : Machine x n k (spare (Pilot.pad s))) :
    Machine (frame x 1464) (n+2145) k s ∧
    Shows (frame x (1464+29*k)) (n+2145) (Rim.stage 3) := by
  obtain ⟨h,v⟩ := advancePad a
  have z : Packed (frame x 488) (n+715) 0 [false,false] := by
    refine ⟨?_,?_,trivial⟩
    · intro i l
      change West (frame x 488) (n+715) i=_
      rw [h.west,Pilot.pad,Rec.concat,if_pos l]
    intro i l
    rw [Nat.add_assoc]
    change West (frame x 488) (n+715) (715+i)=_
    rw [h.west,Pilot.pad,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left,
      Rearm.prep,Rec.concat,if_pos l]
  rw [Ruler.add] at v
  have f := Rim.amplify (i:=1) (r:=2) h.space v (h.live.packed z) (by decide)
  have g := (boosted h).1
  rw [←Ruler.add,Nat.add_assoc n] at g
  rw [←Ruler.add,←Ruler.add,Nat.add_assoc n,show 488+(29*k+488*2)=1464+29*k by omega] at f
  exact ⟨g,f⟩

end Product.Balance.Triple

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
