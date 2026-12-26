import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerSeed

/-! Before the first detected trit, the actual output
from tick zero is alternating. Disabling one cell in the header
rather than the receiver keeps it alternating forever. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
variable {x : Row} {n t j : Nat} {b : Bool}
def tally (w : List Bool) := 32+amount w

theorem phase (w : List Bool) : total w=54+date (tally w) := by
  unfold total date tally
  rw [show (32+amount w)%2=amount w%2 by omega]
  omega

theorem awake (w : List Bool) : low (tally w)=low (w.count true) ∧
    upper (tally w)=upper (w.count true) := by
  simp only [upper,low,tally,amount,decide_eq_decide]
  omega

theorem prep (g : Strip x n 589 initial) (h : Before x n 4 54) :
    Strip (frame x 54) n 589 converter ∧ Shows x (n+589) (wave 54) := by
  have e := (g.apply h.seen).residue first54.1
  have f := g.visible (by decide) h.seen
  rw [first54.2] at f
  rw [show (Rearm.carrier 4 54).length=54 by simp [Rearm.carrier]] at e
  exact ⟨e,f⟩

theorem live (w : List Bool) (s : RingScan.Tape) :
    Shows (seed w s true) 2021 (wave 54) ∧
    Output (frame (seed w s true) 54) 2021 (tally w) := by
  obtain ⟨u,v⟩ := warmed w s
  obtain ⟨g,h⟩ := prep (dawn w s true) (fun i l => u.prior i (by omega))
  rw [show 982+29*amount w=54+29*tally w by unfold tally;omega] at u v
  rw [Ruler.add] at v
  exact ⟨h,conversion (by decide) (Rearm.ready u).prior v g⟩

theorem before (w : List Bool) (s : RingScan.Tape) (h : j<total w) :
    trit (seed w s true) 2021 j=turn j := by
  obtain ⟨a,b⟩ := live w s
  by_cases l : j<54
  · have g := a j (by simp [wave,l])
    simpa [wave] using g
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [phase] at h
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact (b.quiet r (by omega)).trans (by unfold turn;rw [show (54+r)%2=r%2 by omega])

theorem silent (w : List Bool) (s : RingScan.Tape) (j : Nat) :
    trit (seed w s false) 2021 j=turn j := by
  have e : ∀i≥(-1:Int),seed w s false i=Tile.Board.seed Tile.Board.ordinary (form w) false i := by
    intro i l
    rw [seed,Tile.Board.seed,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
  have a : Quiet (seed w s false) 2 23 := by
    intro i
    rw [←Tile.Board.quiet Tile.Board.ordinary (length w) i,
      Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  have u : Quiet (seed w s false) 1432 4 := by
    intro i
    have z := a.through (u:=[false,false]) (v:=[]) (pair w s false)
    exact (z i).trans (clock_congr (by simp;omega))
  obtain ⟨g,h⟩ := prep (dawn w s false) (fun i _ => u i)
  by_cases l : j<54
  · have q := h j (by simp [wave,l])
    simpa [wave] using q
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have d : Before (frame (seed w s false) 54) 1432 0 (r+1) := by
    intro i _
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (u _).trans (clock_congr (by omega))
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact (quietPair d g (j:=r) (by omega)).trans (by unfold turn;rw [show (54+r)%2=r%2 by omega])

theorem oneSite (w : List Bool) (s : RingScan.Tape) (i : Int) :
    seed w s true i=(if i=Tile.Board.pin (form w) then false else seed w s false i) ∧
    seed w s false (Tile.Board.pin (form w))=true := by
  have f := Carrier29.control (form w) (i-↑(715*(form w).length:Nat))
  constructor
  · by_cases e : i≤ -2
    · rw [if_neg (by unfold Tile.Board.pin;omega),seed,seed]
      split <;> first | rfl | split <;> first | rfl | rw [if_pos e,if_pos e]
    simp only [seed,if_neg e,if_neg (show ¬i≤ -2021 by omega),if_neg (show ¬i≤ -1432 by omega),
      f.1,show i-↑(715*(form w).length:Nat)=8 ↔ i=Tile.Board.pin (form w) by
        unfold Tile.Board.pin;omega]
  rw [seed,if_neg (by unfold Tile.Board.pin;omega),if_neg (by unfold Tile.Board.pin;omega),
    if_neg (by unfold Tile.Board.pin;omega),Tile.Board.pin,Int.add_sub_cancel]
  exact f.2
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
