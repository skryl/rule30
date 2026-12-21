import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanCuts

/-! Compare the live cell to its untriggered copy.
A sequence of internal checkpoints protects the fixed receiver up
to the last 43 ticks. A finite strip proof handles those ticks. -/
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

open Rearm (West)

structure Race (x y : Row) (n k : Nat) (b : Bool) : Prop where
  space : 2≤n
  shared : West x n=West y n
  cell : Cell x n b
  old : Arrival x n 0 (29*k)
  silent : Quiet y n 0

variable {x y : Row} {n k i d z r s : Nat} {b : Bool}

theorem Race.twin (g : Race x y n k b) : Cell y n b := by
  rw [Cell,Strip,←g.shared]
  exact g.cell

theorem Race.inlet (g : Race x y n k b) : Trail x y n (29*k) :=
  startTogether g.shared g.space g.old.prior g.silent

theorem Race.first (g : Race x y n k b) :
    Arrival x (n+715) 5 (29*k+488) ∧ Quiet y (n+715) 5 :=
  ⟨g.old.next g.space g.cell.pads.1.1,fun _ => g.twin.pads.1.1.idle (fun j _ => g.silent j)⟩

theorem Race.pad (g : Race x y n k b) : Trail x y (n+715) (29*k+488) :=
  startTogether (farther g.shared (by omega)) (by omega) g.first.1.prior g.first.2

theorem Race.inside (g : Race x y n k b) (c : Checkpoint.Pad i z d) :
    Trail x y (n+715+z) (29*k+488+d) := by
  have l := g.space
  have p := g.old.packed g.cell.pads.1
  have h := Rim.amplify (i:=0) (r:=1) l g.old.active ⟨p.1,trivial⟩ (by decide)
  rw [←Ruler.add] at h
  have a := (g.first.1.packed (v:=[false]) ⟨g.cell.pads.1.2.1,trivial⟩).1
  refine c.relay (by omega) g.pad h a ?_
  intro t
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (g.first.2 _).trans (clock_congr (by omega))

theorem Race.exit (g : Race x y n k b) : Trail x y (n+2075) (29*k+1464) := by
  have q : Quiet y (n+1430) 10 := fun _ => g.twin.pads.1.2.1.idle (fun j _ => g.first.2 j)
  have e : Quiet y (n+2075) 15 :=
    (frontPass b).silent (g.twin.part (i:=1430) (m:=645) (by decide)) q
  have a := (g.cell.opening g.space g.old).live
  exact startTogether (farther g.shared (by omega)) (by omega) (fun j h => a.prior j (by omega)) e

def internal (b : Bool) (r : Nat) := advance ((stage 2).take r) (plate b)

theorem clear (b : Bool) : ∀r : Fin 43,
    ¬∀i : Fin 12,(internal b r.val).testBit (19+r.val+i.val)=Mark.symbol.testBit i.val := by
  cases b <;> decide +kernel

theorem Race.last (g : Race x y n k b) (l : r<43) :
    ¬Mark.present (frame x (29*k+976+r)) (n+1449+r) := by
  have f := g.cell.opening g.space g.old
  have q := f.gate.wait (Strip.cycle (Pilot.quiet b).1) f.entry (Nat.le_refl k)
  have a : Shows (frame (frame x 976) (29*k)) (n+1430) ((stage 2).take r) := by
    intro i h
    rw [List.getElem_take]
    exact f.data i (by rw [List.length_take] at h;omega)
  have v := q.apply a
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,Nat.add_comm 976 (29*k),List.length_take,
    Nat.min_eq_left (by rw [show (stage 2).length=56 by decide];omega : r≤(stage 2).length)] at v
  intro y
  apply clear b ⟨r,l⟩
  intro i
  have u : frame x (29*k+976+r) (-↑(n+1430+(19+r+i.val):Nat))=
      (internal b r).testBit (19+r+i.val) := v _ (by omega)
  rw [show n+1430+(19+r+i.val)=n+1449+r+i.val by omega] at u
  exact u.symm.trans (y _ i.isLt)

theorem Race.before (g : Race x y n k b) (e : ¬Mark.present (frame y s) (n+r))
    (l : r<1492) (f : s+473=29*k+r) :
    ¬Mark.present (frame x s) (n+r) := by
  by_cases u : r≤946
  · exact g.inlet.transfer e (by omega)
  by_cases v : r≤1207
  · exact g.pad.transfer e (by omega)
  by_cases a : r≤1370
  · exact (g.inside Checkpoint.one).transfer e (by omega)
  by_cases c : r≤1424
  · exact (g.inside Checkpoint.two).transfer e (by omega)
  by_cases d : r≤1457
  · exact (g.inside Checkpoint.three).transfer e (by omega)
  have h := g.last (r:=r-1449) (by omega)
  rw [show 29*k+976+(r-1449)=s by omega,show n+1449+(r-1449)=n+r by omega] at h
  exact h

theorem Race.earlier (g : Race x y n k b) (e : ¬Mark.present (frame y s) (n+r))
    (l : r<3741) (f : s+1546≤29*k+r) :
    ¬Mark.present (frame x s) (n+r) := by
  by_cases h : r≤3092
  · exact g.inlet.transfer e (by omega)
  exact g.exit.transfer e (by omega)

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
