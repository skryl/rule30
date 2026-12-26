import Rule30.SuccinctBalanceLane

/-! Exactly one of the five relative tracks can see a mark
up to and including the first firing. Until tick 839 we transfer
absence from an idle orbit. Then we use the recorded boundary traces
of five successively deeper cuts and finally the gate itself. -/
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
set_option maxRecDepth 48000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile.Triple
open Rearm (West)
attribute [local irreducible] Rule30.run

theorem extra : Checkpoint.Pad 21 352 236 := by constructor <;> decide +kernel

theorem near : Segment 33 531 352 57 := by constructor <;> decide +kernel
theorem edge : Segment 37 593 409 48 := by constructor <;> decide +kernel
theorem crest : Segment 40 645 457 38 := by constructor <;> decide +kernel
theorem late : Segment 42 680 495 21 := by constructor <;> decide +kernel
theorem far : Segment 43 698 516 13 := by constructor <;> decide +kernel

theorem finalTicks : ∀r : Fin 3, ∀j : Fin 5,
    field (internal true (41+r.val)) (2+r.val+29*j.val)=Mark.symbol →
    r.val=2 ∧ j.val=2 := by decide +kernel

variable {x y : Row} {n u j : Nat}

theorem ending (g : Race x y n 0 true) (e : 1017≤u) (l : u≤1019) (b : j≤4)
    (h : Mark.present (frame x u) (n+(415+u+29*j))) : u=1019 ∧ j=2 := by
  have f := g.cell.opening g.space g.old
  have a : Shows (frame x 976) (n+1430) ((stage 2).take (u-976)) := by
    intro i d
    rw [List.getElem_take]
    have w := f.data i (by rw [List.length_take] at d;omega)
    rw [show 29*0=0 by rfl,Ruler.origin] at w
    exact w
  have z := f.gate.apply a
  rw [List.length_take,Nat.min_eq_left (by rw [show (stage 2).length=56 by decide];omega :
    u-976≤(stage 2).length),←Ruler.add,show 976+(u-976)=u by omega] at z
  rw [show n+(415+u+29*j)=n+1430+(2+(u-1017)+29*j) by omega] at h
  have w := found z (by omega) h
  rw [show u-976=41+(u-1017) by omega] at w
  have d : u-1017=2 ∧ j=2 := finalTicks ⟨u-1017,by omega⟩ ⟨j,by omega⟩ w
  omega

theorem exclusive (g : Race x y n 0 true) (a : u≤1019) (b : j≤4)
    (q : ¬Mark.present (frame y u) (n+(415+u+29*j)))
    (h : Mark.present (frame x u) (n+(415+u+29*j))) : u=1019 ∧ j=2 := by
  by_cases e : u≤415
  · exact False.elim (g.inlet.transfer q (by omega) h)
  by_cases e : u≤676
  · exact False.elim (g.pad.transfer q (by omega) h)
  by_cases e : u≤796
  · exact False.elim ((g.inside extra).transfer q (by omega) h)
  by_cases e : u≤839
  · exact False.elim ((g.inside Checkpoint.one).transfer q (by omega) h)
  by_cases e : u<897
  · exact False.elim (segment g near (by omega) (by omega) a b h)
  by_cases e : u<945
  · exact False.elim (segment g edge (by omega) (by omega) a b h)
  by_cases e : u<983
  · exact False.elim (segment g crest (by omega) (by omega) a b h)
  by_cases e : u<1004
  · exact False.elim (segment g late (by omega) (by omega) a b h)
  by_cases e : u<1017
  · exact False.elim (segment g far (by omega) (by omega) a b h)
  exact ending g (by omega) a b h

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile.Triple
end Rule30.LampStop.Carrier29.Rim
