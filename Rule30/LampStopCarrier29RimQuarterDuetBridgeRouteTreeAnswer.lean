import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeRow

/-! One stationary two-word receiver for the whole binary tree.
The dates are conclusions. The decision rule only uses the first matching word. -/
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


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching

open Rearm (West)
open Token

variable {d : Nat}

def reply (c : Bool) (x : Row) := if c then Tile.fires x else Tile.Negative.reply x

theorem locatedAt (p : Tree d) (b c : Bool) (t : Nat) :
    reply c (run (start p b) t) ↔
      Match c (frame (bare p b) t) (t+468+move d+c.toNat) := by
  cases c with
  | false =>
    change Tile.Negative.reply _ ↔ Tile.Negative.present _ (t+468+move d)
    unfold Tile.Negative.reply Tile.Negative.present start
    simp only [Sensor.move,Ruler.frame,show ∀i : Nat,
      (-↑(t+468+move d+i:Nat):Int)+↑t = -468-↑i+ -↑(move d) by intro;omega]
  | true =>
    change Tile.fires _ ↔ Tile.Mark.present _ (t+468+move d+1)
    unfold Tile.fires Tile.Mark.present start
    simp only [Sensor.move,Ruler.frame,show ∀i : Nat,
      (-↑(t+468+move d+1+i:Nat):Int)+↑t = -469-↑i+ -↑(move d) by intro;omega]

theorem silent (p : Tree d) (t : Nat) : ¬Tile.answer (run (start p false) t) := by
  have w := missing (install p false) (dark p) t
  rintro (h|h)
  · exact unseen w (by omega : 2≤t+468+move d+true.toNat) true
      ((locatedAt p false true t).mp h)
  exact unseen w (by omega : 2≤t+468+move d+false.toNat) false
    ((locatedAt p false false t).mp h)

theorem onset (p : Tree d) : Tile.Response (start p true) (date p) (result p) := by
  obtain ⟨u,v,j,e,h⟩ := place p
  have w := install p true
  have same := w.trans (install p false).symm
  rw [j] at w
  have r := literalReady (k:=0) w (by decide) (fire p)
  rw [Nat.zero_add] at r
  have resultAt : reply (result p) (run (start p true) (date p)) := by
    rw [locatedAt,show date p+468+move d+(result p).toNat=
      2+rays u+1491+(result p).toNat by omega,←h]
    exact marked r
  have cell : run (start p true) (date p) (-469)=result p := by
    have z := value r
    rw [h,Ruler.frame,show (-↑(2+rays u+1492:Nat):Int)+↑(date p)= -469+ -↑(move d) by omega] at z
    rw [start,Sensor.move]
    exact z
  refine ⟨⟨fun a => cell.symm.trans (Tile.raw a),?_⟩,
    ⟨fun a => cell.symm.trans (Tile.Negative.raw a),?_⟩,cell,?_⟩
  · intro b
    rw [b] at resultAt
    exact resultAt
  · intro b
    rw [b] at resultAt
    exact resultAt
  intro t l
  have quiet (c : Bool) : ¬reply c (run (start p true) t) := by
    rw [locatedAt]
    exact noEarly w (by decide) same (fire p) (dark p)
      (by omega) (by unfold Line;omega) (by omega)
  exact fun z => z.elim (quiet true) (quiet false)

/-- An observer checks the same sites from tick zero, with no clock or path input. -/
theorem answers (p : Tree d) (b c : Bool) (t : Nat) :
    Tile.Response (start p b) t c ↔ b=true ∧ t=date p ∧ c=result p := by
  cases b
  · exact ⟨fun h => False.elim (silent p t h.here),fun h => False.elim (Bool.false_ne_true h.1)⟩
  constructor
  · intro g
    exact ⟨rfl,g.unique (onset p)⟩
  rintro ⟨_,rfl,rfl⟩
  exact onset p

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
end Rule30.LampStop.Carrier29.Rim
