import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortCompact

/-! A programmable four-digit displacement keeps the AND live. Two
following Rule 30 operations use this surviving command. -/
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
set_option maxRecDepth 7200
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run Ruler.frame
open ALU (Bus)

def Register (x : Row) (u : Int) (z : Nat) (a : Bool) :=
  x (u+6)=low z ∧ x (u+5)=upper z ∧ x (u+3)=third z ∧ x u=low (z/8) ∧
  x (u+9)=(!a) ∧ run x 5 (u+5)=ALU.first z a ∧ run x 6 (u+6)=ALU.second z a

theorem action {x : Row} {u : Int} {d m : Nat} {a : Bool}
    (h : Bus x u (shadow d m a) a) : Register x u (sum d m a) a := by
  have g := bits (shadow d m a) a
  have b := h.live
  dsimp only at b
  rw [phaseLock] at g b
  have v (c : Bool) (z : Nat) :
      low (z+16*c.toNat)=low z ∧ upper (z+16*c.toNat)=upper z ∧
      third (z+16*c.toNat)=third z ∧ low ((z+16*c.toNat)/8)=low (z/8) := by
    cases c <;> simp [third,upper,low] <;> omega
  obtain ⟨v0,v1,v2,v3⟩ := v a (sum d m a)
  rw [v0,v1,v2,v3] at g
  unfold ALU.first ALU.second at b
  rw [v3,show (sum d m a+16*a.toNat)%8=sum d m a%8 by omega] at b
  have r (i : Nat) (l : i<13) := h i l
  rw [←r 6 (by decide),←r 7 (by decide),←r 9 (by decide),←r 12 (by decide),
    show u+12-↑(6:Nat)=u+6 by omega,show u+12-↑(7:Nat)=u+5 by omega,
    show u+12-↑(9:Nat)=u+3 by omega,show u+12-↑(12:Nat)=u by omega] at g
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2,b⟩

/-- All four digits and two further operations are on the unaltered row.
Changing the offset does not change which two literals enter the decision. -/
theorem arithmetic (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) :
    let x := board d w j p q
    let a := command w j x
    let m := count w j
    let b := tick d w j a
    a=(p&&q) ∧ run x (event d w) (mark d w)=high m a ∧
    Register (run x b) (site d w j a) (sum d m a) a :=
  ⟨(physical d w j p q).1,(physical d w j p q).2.2,action (physical d w j p q).2.1⟩

theorem sensitivity (z : Nat) (a : Bool) :
    (ALU.first z (!a)≠ALU.first z a ↔ z%8=0) ∧ (ALU.second z (!a)≠ALU.second z a ↔ z%8=5) := by
  cases a <;> cases h : low (z/8) <;> simp [ALU.first,ALU.second,h] <;> omega

/-- The active-low control is essential to the fifth update exactly at
the zero residue and to the sixth update exactly at residue five. -/
theorem diagnostic (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) :
    let x := board d w j p q
    let a := command w j x
    let z := sum d (count w j) a
    let u := site d w j a
    let y := run x (tick d w j a)
    let v := ALU.wire y u (!a)
    y (u+9)=(!a) ∧
    (run v 5 (u+5)≠run y 5 (u+5) ↔ z%8=0) ∧
    (run v 6 (u+6)≠run y 6 (u+6) ↔ z%8=5) := by
  have h := (physical d w j p q).2.1
  let a := command w j (board d w j p q)
  have b := h.drive (!a)
  have e := h.live
  dsimp only [a] at b e ⊢
  rw [b.1,b.2,e.2.1,e.2.2]
  have g := sensitivity (shadow d (count w j) a+a.toNat) a
  rw [show (shadow d (count w j) a+a.toNat)%8=sum d (count w j) a%8 by rw [phaseLock];omega] at g
  exact ⟨e.1,g⟩

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
