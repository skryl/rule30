import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerSilent

/-! Recover the raw sensor prefix by inverting a
quiet passage. The first-hit proof for a data tile therefore applies
unchanged to the richer, continuing arithmetic program. -/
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West carrier preload prep)
variable {x y : Row} {s : RingScan.Tape} {n k w m p q t z : Nat}

theorem rewind (l : 2≤n) (b : Before x n p t) :
    West x n=preload (carrier p t) (West (frame x t) n) := by
  have f := Rearm.move l b.seen
  rw [show (carrier p t).length=t by simp [carrier]] at f
  rw [f,preload,Repeat.unpacked]

theorem recover (a : Pass w m p q) (e : phaseAt w p (t%29)%2^m=z)
    (h : Agree s z.testBit m) : Agree (preload (carrier p t) s) w.testBit m := by
  obtain ⟨x,f,v⟩ := mock w.testBit p
  have y : Strip x 2 m w := by rw [Strip,f];exact fun _ _ => rfl
  have d : Before x 2 p t := fun i _ => v i
  have u := a.ready y d e
  have r : Agree s (West (frame x t) 2) m := fun i l => (h i l).trans (u i l).symm
  have j := r.undo (carrier p t)
  rw [←rewind (by omega) d,f] at j
  exact j

theorem face (s : RingScan.Tape) :
    Agree (Pilot.setup true s) (Tile.word true).testBit 2075 := by
  have u : Agree (Pilot.load true s) (Pilot.plate true).testBit 645 :=
    fun _ l => if_pos l
  have y := recover (Tile.frontPass true) (Tile.positions true).1 u
  intro i h
  by_cases a : i<715
  · rw [Pilot.setup,Pilot.pad,Rec.concat,if_pos a,←(Tile.placement true).1,
      Tile.slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [a]
  by_cases b : i<1430
  · rw [Pilot.setup,Pilot.pad,Rec.concat,if_neg a,prep,Rec.concat,if_pos (by omega),
      ←(Tile.placement true).2.1,Tile.slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [show i-715<715 by omega,show 715+(i-715)=i by omega]
  rw [Pilot.setup,Pilot.pad,Rec.concat,if_neg a,prep,Rec.concat,if_neg (by omega),
    y _ (by omega),Tile.start,Tile.slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [show i-715-715<645 by omega,show 1430+(i-715-715)=i by omega]

theorem earlier {j t : Nat} (h : Agree (West x n) (Tile.word true).testBit 2075)
    (l : j<1492) :
    Tile.Mark.present (frame x t) (n+j) ↔
    Tile.Mark.present (frame (complete x n (Tile.word true).testBit) t) (n+j) := by
  unfold Tile.Mark.present
  exact forall_congr' fun i => forall_congr' fun e => by
    rw [Ruler.same (localCopy h) _ _ (by omega)]

theorem low {u : List Op} {d : Nat} (a : Machine x n 0 (supply u d))
    (l : t<1019) : ¬Tile.Mark.present (frame x t) (n+(473+t)) := by
  have h := a.west
  rw [returnInstall] at h
  have b : Agree (West x n) (Tile.word true).testBit 2075 := by rw [h];exact face _
  obtain ⟨y,f,g⟩ := mock (supply u d) 0
  let v := Sensor.translate y (↑n-2)
  have w : West v n=supply u d := by
    rw [←f]
    funext i
    change y (-↑(n+i:Nat)+(↑n-2))=y (-↑(2+i:Nat))
    congr 1
    omega
  have d' : Quiet v n 0 := by
    intro i
    rw [←g i,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,Sensor.move,Sensor.move]
    congr 2 <;> omega
  let z := (Tile.word true).testBit
  have p : Partial x n 0 z 2075 := ⟨a.space,a.live,b⟩
  have c : Tile.Cell (complete x n z) n true := by
    rw [Tile.Cell,Strip,completed]
    exact fun _ _ => rfl
  have r : Tile.Race (complete x n z) (complete v n z) n 0 true := by
    refine ⟨a.space,by rw [completed,completed],c,p.finish.live,?_⟩
    have e : ∀i≥(1:Int)-↑n,complete v n z i=v i := fun i _ => if_neg (by omega)
    intro i
    rw [←d' i,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  have m : Agree (West v n) z 2075 := by rw [w,returnInstall];exact face _
  rw [earlier b (by omega)]
  apply r.before _ (by omega) (by omega)
  rw [←earlier m (by omega)]
  exact Safe.excludes (idleStock u d) a.space w d' _ _ (by omega)

theorem high {u : List Op} {d : Nat} (a : Machine x n k (supply u d)) :
    Tile.Mark.present (frame x (1019+29*k)) (n+1492) := by
  have h := a.west
  rw [returnInstall] at h
  have b : Agree (West x n) (Tile.word true).testBit 2075 := by rw [h];exact face _
  have p : Partial x n k (Tile.word true).testBit 2075 := ⟨a.space,a.live,b⟩
  have c : Tile.Cell (complete x n (Tile.word true).testBit) n true := by
    rw [Tile.Cell,Strip,completed]
    exact fun _ _ => rfl
  have r := Tile.Mark.hit (c.opening a.space p.finish.live)
  intro i l
  rw [Ruler.same (localCopy b) _ _ (by omega)]
  exact r _ l

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
