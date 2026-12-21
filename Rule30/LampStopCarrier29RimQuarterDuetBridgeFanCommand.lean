import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanMemory

/-! A computation following the first address-dependent
reply. At a second fixed physical site, the fresh zero test
combines that reply with the next independent stored operand.
A one-site diagnostic at the first detector switches the truth
table of the second gate. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

variable {x : Row} {v : Cells} {j : Nat}

theorem Fresh.again (s : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v j)) (e : Bool) :
    let z := frame (change (run x (date j)) e) 1620
    Ready z 2718 (v j ^^ e).toNat (v (j+1)) := by
  obtain ⟨z,w⟩ := s.restart a e
  exact w.atCell (by decide) z 0

theorem Fresh.gateAfter (s : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v j)) (e : Bool) :
    run (change (run x (date j)) e) 2639 (-1571)=(!(v j ^^ e) && v (j+1)) := by
  have f := (s.again a e).output 0 (Nat.zero_le _)
  rw [←Ruler.add,Ruler.frame,show ∀b : Bool, decide (0=b.toNat)=(!b)
    by decide] at f
  exact f

theorem Fresh.executed (s : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v j)) :
    run x (date j+2639) (-1571)=(!v j && v (j+1)) := by
  have h := s.gateAfter a false
  rw [Bool.xor_false] at h
  rw [run_add]
  exact h

namespace Memory

variable {w : List Bool} {a : Table}

theorem fresh (h : w.count true<a.length) (e : Bool) :
    let d := a[w.count true]
    let z := frame (change (run (board a w true) (date (index w))) e) 1620
    Arrival z 2718 0 (29*(d.1 ^^ e).toNat) ∧
    Stock z 2718 (suffix (memory a w.length) (index w)) ∧
    Ready z 2718 (d.1 ^^ e).toNat d.2 := by
  have g := Board.stocked (memory a w.length) (slots w) true
  have f := active h
  have d := g.restart f e
  have q := g.again f e
  dsimp only
  rw [←(read h).1,←(read h).2]
  exact ⟨d.1,d.2,q⟩

theorem command (h : w.count true<a.length) :
    let x := board a w true
    let t := date (index w)
    let d := a[w.count true]
    Response x t d.1 ∧ run x (t+2639) (-1571)=(!d.1 && d.2) ∧
    run (change (run x t) true) 2639 (-1571)=(d.1 && d.2) := by
  have g := Board.stocked (memory a w.length) (slots w) true
  have f := active h
  have z := g.executed f
  have r := g.gateAfter f true
  rw [(read h).1,(read h).2] at z r
  rw [Bool.xor_true,Bool.not_not] at r
  exact ⟨reached h,z,r⟩

theorem physical (h : w.length<a.length) :
    ∀t b,Response (board a w true) t b →
      run (board a w true) (t+2639) (-1571)=(!b && (a[w.count true]'(
        Nat.lt_of_le_of_lt (List.count_le_length : w.count true≤w.length) h)).2) := by
  intro t b r
  have m := Nat.lt_of_le_of_lt (List.count_le_length : w.count true≤w.length) h
  obtain ⟨u,z,_⟩ := command m
  obtain ⟨e,b'⟩ := r.unique u
  rw [e,b']
  exact z

end Memory

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
