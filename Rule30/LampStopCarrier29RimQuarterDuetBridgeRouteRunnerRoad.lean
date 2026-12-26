import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerLoop

/-! A powered receiver with an arbitrary history prior
to its first live marker. A quiet reference row certifies that no
answer occurred earlier, without any changes on the active orbit. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

open Rearm (West)
open Tile (Cells)

variable {x : Row} {n p r k t j : Nat} {w : Cells} {a : Bool}

theorem moveTrit (x : Row) (n p t : Nat) :
    trit (Sensor.translate x (-↑n)) p t=trit x (p+n) t := by
  rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    Ruler.frame,Ruler.frame,Sensor.move,Sensor.move]
  congr 2 <;> omega

theorem movePilot (u : Pair.Signal x (j+n) p t (some a)) :
    Pair.Signal (Sensor.translate x (-↑n)) j p t (some a) := by
  refine ⟨u.aligned,fun i l => (moveTrit _ _ _ _).trans (u.prior i l),?_⟩
  intro i l
  have h := moveTrit x n j (t+i)
  rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,Ruler.add,Ruler.add] at h
  exact h.trans (u.active i l)

theorem moveWest (x : Row) (n j : Nat) :
    West (Sensor.translate x (-↑n)) j=West x (j+n) := by
  funext i
  change x (-↑(j+i:Nat) + (-↑n))=x (-↑(j+n+i:Nat))
  congr 1
  omega

theorem loaded (h : West x 2840=supply r w) : Road x 2 r w := by
  rw [supply] at h
  obtain ⟨b,k⟩ := fromUses h
  obtain ⟨u,f⟩ := fromPads k
  rw [show 2840+199+481*r+715*compensate r=2+width r by unfold width;omega] at f
  refine ⟨b,u,?_⟩
  intro j i l
  change x (-↑(2+width r+3741*j+i:Nat))=_
  rw [Nat.add_assoc]
  change West x (2+width r) (3741*j+i)=_
  rw [f,Tile.Board.west,show (3741*j+i)/3741=j by omega,show (3741*j+i)%3741=i by omega]

theorem cover (h : West x 2840=supply r w)
    (p : Pair.Signal x 2840 16 (2043+29*k) (some a)) (l : 12≤r) (d : t≤boot r) :
    ¬Tile.answer (run (station x r) t) := by
  let y := board false false r w [] false
  have e : West y 2840=supply r w := (cut (cut (west false false r w [] false)).2).2
  obtain ⟨s,c,g,_⟩ := full (west false false r w [] false)
  have q := quiet s c (disabled _ _ _ _ (m:=0) rfl)
  have u := g.blank q t
  have f := loaded h
  have z : West (frame x t) (t+width r-boot r+468)=West (frame y t) (t+width r-boot r+468) :=
    coverLine p q f.use g.use (z:=compensate r) f.rest g.rest
      (h.trans e.symm) (by decide) (by unfold width boot;omega)
      (by unfold boot at d;omega) (by unfold width boot;omega)
  have m : 2840≤t+width r-boot r+468 := by unfold width boot;omega
  rintro (b|b)
  · apply u.yes (t+width r-boot r+468+1) (by omega)
    intro i a'
    change West (frame y t) (t+width r-boot r+468+1) i=_
    rw [←Tile.farther z (m:=t+width r-boot r+468+1) (by omega)]
    have aa := b i a'
    rw [station,Sensor.move] at aa
    change frame x t (-↑(t+width r-boot r+468+1+i:Nat))=_
    rw [Ruler.frame,show (-↑(t+width r-boot r+468+1+i:Nat):Int)+↑t=
      -469-↑i+(↑(boot r)-↑(width r)) by omega]
    exact aa
  apply u.no _ m
  intro i a'
  change West (frame y t) (t+width r-boot r+468) i=_
  rw [←z]
  have aa := b i a'
  rw [station,Sensor.move] at aa
  change frame x t (-↑(t+width r-boot r+468+i:Nat))=_
  rw [Ruler.frame,show (-↑(t+width r-boot r+468+i:Nat):Int)+↑t=
    -468-↑i+(↑(boot r)-↑(width r)) by omega]
  exact aa

theorem launch (u : Pair.Signal x (2077+n) 9 (1470+29*k) (some a))
    (b : Bool) (h : West x (2077+n)=Rec.concat (code b).testBit 763 (supply r w))
    (l : 12≤r) (e : k+r*(Logic.output a b).toNat=Tile.address w j) :
    Selected (station (Sensor.translate x (-↑n)) r) (boot r+Tile.date j) (w j) (Tile.suffix w j) := by
  rw [←moveWest] at h
  obtain ⟨s,c⟩ := cut h
  have z := writeAt (b:=b) (by decide) (movePilot u) s
  rw [show 1470+29*k+573=2043+29*k by omega] at z
  exact ((loaded c).select z e).fromStart (fun _ d => cover c z l (by omega))

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
