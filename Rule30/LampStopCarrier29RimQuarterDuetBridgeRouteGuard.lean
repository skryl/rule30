import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteBlank

/-! Finite phase checks for guard words.
The order of the simple slots is unrestricted. -/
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
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route

def checked (u m p q : Nat) := u%2^12=edge p ∧ Tile.Mark.clear (patch u m q) ∧
    Tile.Negative.clear (patch u m q)

theorem padCheck : ∀p : Fin 29,checked (Carrier29.word false p.val) 715 p.val (p.val+5) := by
  unfold checked Tile.Mark.clear Tile.Negative.clear
  decide +kernel

theorem useCheck : ∀p : Fin 29,checked (Pair.Op.use.word p.val) 481 p.val (p.val+4) := by
  unfold checked Tile.Mark.clear Tile.Negative.clear
  decide +kernel

theorem endCheck : ∀p : Fin 29,checked (Pair.Op.release.word p.val) 199 p.val (p.val+1) := by
  unfold checked Tile.Mark.clear Tile.Negative.clear
  decide +kernel

theorem headCheck (b : Bool) : ∀p : Fin 29,
    phaseAt (Tile.dawn b) 23 p.val%2^12=edge (23+p.val) := by
  cases b <;> decide +kernel

theorem small {u m p q : Nat} (h : 12≤m ∧ m≤3741) (c : checked u m p q) : Guard u m p q :=
  ⟨h,c.1,c.2.1,c.2.2⟩

theorem guardPad (p : Nat) : Guard (Carrier29.word false p) 715 p (p+5) := by
  have h := small (by decide) (padCheck ⟨p%29,by omega⟩)
  have q := Guard.period (s:=p) (t:=p+5) h (by dsimp;omega) (by dsimp;omega)
  simpa only [Carrier29.word,Nat.mod_mod] using q

theorem guardUse (p : Nat) : Guard (Pair.Op.use.word p) 481 p (p+4) := by
  have h := small (by decide) (useCheck ⟨p%29,by omega⟩)
  have q := Guard.period (s:=p) (t:=p+4) h (by dsimp;omega) (by dsimp;omega)
  simpa only [Pair.Op.word,Nat.mod_mod] using q

theorem guardEnd (p : Nat) : Guard (Pair.Op.release.word p) 199 p (p+1) := by
  have h := small (by decide) (endCheck ⟨p%29,by omega⟩)
  have q := Guard.period (s:=p) (t:=p+1) h (by dsimp;omega) (by dsimp;omega)
  simpa only [Pair.Op.word,Nat.mod_mod] using q

theorem guardStock {x : Row} {n : Nat} {v : Tile.Cells}
    (s : Tile.Fresh x n v) (h : Quiet x n 23) (t : Nat) : Blank (frame x t) n (23+t) := by
  refine ⟨?_,fun _ l => s.absent h _ t l,fun _ l => Tile.Negative.absent s h _ t l⟩
  have y := s.all h 0 t
  have q := headCheck (v 0) ⟨t%29,by omega⟩
  have e : edge (23+t%29)=edge (23+t) := edge_time (by omega)
  exact (y.take (by decide : 12≤3741)).residue (q.trans e)

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
