import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteCover

/-! First contact at the physical site through all ticks
from the raw initial configuration. A fixed spatial translation
places the detector on the same sites as the original table. -/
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

open Rearm (West)
open Tile (Cells)

def station (x : Row) (r : Nat) := Sensor.translate x (↑(boot r)-↑(width r))

variable {x y : Row} {a b : Bool} {v : Cells} {w : List Bool} {r j m t k : Nat}

theorem shift (x : Row) (r : Nat) :
    run (station x r) (boot r)=translate x 2 r := by
  funext i
  rw [station,Sensor.move,translate,Sensor.translate,Ruler.frame]
  congr 1
  omega

theorem clear (l : 12≤r)
    (h : ∀s≥2840,¬Tile.Mark.present (frame x t) s)
    (g : ∀s≥2840,¬Tile.Negative.present (frame x t) s) :
    ¬Tile.answer (run (station x r) t) := by
  have z : 2840≤t+width r-boot r+468 := by unfold width boot;omega
  rintro (u|u)
  · apply h (t+width r-boot r+468+1) (by omega)
    intro i d
    have aa := u i d
    rw [station,Sensor.move] at aa
    rw [Ruler.frame,show (-↑(t+width r-boot r+468+1+i:Nat):Int)+↑t=
      -469-↑i+(↑(boot r)-↑(width r)) by omega]
    exact aa
  apply g _ z
  intro i d
  have aa := u i d
  rw [station,Sensor.move] at aa
  rw [Ruler.frame,show (-↑(t+width r-boot r+468+i:Nat):Int)+↑t=
    -468-↑i+(↑(boot r)-↑(width r)) by omega]
  exact aa

theorem silent (a b : Bool) (r : Nat) (v : Cells) (l : w.length=203*m)
    (e : 12≤r) (t : Nat) :
    ¬Tile.answer (run (station (board a b r v w false) r) t) := by
  obtain ⟨u,y,g,_⟩ := full (west a b r v w false)
  have c := g.blank (quiet u y (disabled _ _ _ _ l)) t
  exact clear e c.yes c.no

theorem prior (a b : Bool) (r : Nat) (v : Cells) (l : w.length=203*m)
    (e : 12≤r) (f : t≤boot r) :
    ¬Tile.answer (run (station (board a b r v w true) r) t) := by
  obtain ⟨u,y,g,_⟩ := full (west a b r v w false)
  have q := quiet u y (disabled _ _ _ _ l)
  have c := g.blank q t
  obtain ⟨_,m',d⟩ := compute a b r v l
  have z := d.cover g m' q ((west _ _ _ _ _ true).trans (west _ _ _ _ _ false).symm) e f
  have h : 2840≤t+width r-boot r+468 := by unfold width boot;omega
  intro p
  rcases p with p|p
  · apply c.yes (t+width r-boot r+468+1) (by omega)
    intro i j
    change West (frame (board a b r v w false) t) (t+width r-boot r+468+1) i=_
    rw [←Tile.farther z (m:=t+width r-boot r+468+1) (by omega)]
    have aa := p i j
    rw [station,Sensor.move] at aa
    change frame (board a b r v w true) t (-↑(t+width r-boot r+468+1+i:Nat))=_
    rw [Ruler.frame,show (-↑(t+width r-boot r+468+1+i:Nat):Int)+↑t=
      -469-↑i+(↑(boot r)-↑(width r)) by omega]
    exact aa
  apply c.no _ h
  intro i j
  change West (frame (board a b r v w false) t) (t+width r-boot r+468) i=_
  rw [←z]
  have aa := p i j
  rw [station,Sensor.move] at aa
  change frame (board a b r v w true) t (-↑(t+width r-boot r+468+i:Nat))=_
  rw [Ruler.frame,show (-↑(t+width r-boot r+468+i:Nat):Int)+↑t=
    -468-↑i+(↑(boot r)-↑(width r)) by omega]
  exact aa

theorem Selected.fromStart (s : Selected (translate x 2 r) t a v)
    (p : ∀i<boot r,¬Tile.answer (run (station x r) i)) :
    Selected (station x r) (boot r+t) a v := by
  rw [←shift] at s
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [run_add];exact s.first.yes
  · rw [run_add];exact s.first.no
  · rw [run_add];exact s.first.data
  · intro i l
    by_cases e : i<boot r
    · exact p _ e
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : boot r≤i)
    rw [run_add]
    exact s.first.prior u (by omega)
  · rw [run_add];exact s.active
  rw [run_add]
  exact s.count

theorem receive (a b : Bool) (r : Nat) (v : Cells) (l : w.length=203*m)
    (f : 12≤r) (e : 3416*m+w.count true+r*(Logic.output a b).toNat=Tile.address v j) :
    Selected (station (board a b r v w true) r) (boot r+Tile.date j) (v j) (Tile.suffix v j) :=
  (selected a b r v l e).fromStart (fun _ d => prior a b r v l f (by omega))

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
