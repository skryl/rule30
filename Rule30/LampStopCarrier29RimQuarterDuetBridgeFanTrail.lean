import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanBoard

/-! Exact agreement of two western half-lines up to a
checkpoint. The two-site input trits determine the whole half-line
there. The ordinary light cone extends that agreement farther west. -/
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

def Trail (x y : Row) (n t : Nat) := ∀i≤t,West (frame x i) n=West (frame y i) n

variable {x y : Row} {n m k p t r j : Nat} {v : Trace}

theorem farther (h : West x n=West y n) (l : n≤m) : West x m=West y m := by
  funext i
  have e : x (-↑(n+(m-n+i):Nat))=y (-↑(n+(m-n+i):Nat)) := congrFun h (m-n+i)
  rw [show n+(m-n+i)=m+i by omega] at e
  exact e

theorem agreement (h : West x n=West y n) (l : 2≤n) (a : Shows x n v) (b : Shows y n v) :
    Trail x y n v.length := by
  intro i f
  have u : Shows x n (v.take i) := by
    intro j z
    rw [List.getElem_take]
    exact a _ (by rw [List.length_take] at z;omega)
  have w : Shows y n (v.take i) := by
    intro j z
    rw [List.getElem_take]
    exact b _ (by rw [List.length_take] at z;omega)
  have d := Rearm.move l u
  have g := Rearm.move l w
  rw [List.length_take,Nat.min_eq_left f,h] at d
  rw [List.length_take,Nat.min_eq_left f] at g
  exact d.trans g.symm

theorem startTogether (h : West x n=West y n) (l : 2≤n) (a : Before x n p t) (b : Quiet y n p) :
    Trail x y n t := by
  have q : Before y n p t := fun i _ => b i
  have d := agreement h l a.seen q.seen
  simpa only [Rearm.carrier,List.length_map,List.length_range] using d

theorem Trail.extend (e : Trail x y n t) (l : 2≤n)
    (a : Shows (frame x t) n v) (b : Shows (frame y t) n v) :
    Trail x y n (t+v.length) := by
  intro i d
  by_cases f : i≤t
  · exact e i f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t≤i)
  rw [Ruler.add,Ruler.add]
  exact agreement (e t (Nat.le_refl _)) l a b j (by omega)

theorem Trail.west (e : Trail x y n t) (h : n≤m) : Trail x y m t :=
  fun i l => farther (e i l) h

theorem Trail.spread (e : Trail x y n t) (f : n+2*(r-t)≤m) :
    West (frame x r) m=West (frame y r) m := by
  by_cases h : r≤t
  · exact farther (e _ h) (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t≤r)
  rw [Ruler.add,Ruler.add]
  funext i
  change frame (frame x t) s (-↑(m+i:Nat))=frame (frame y t) s (-↑(m+i:Nat))
  apply light_cone
  intro z _ hz
  have a : z≤ -↑n := by omega
  have b := congrFun (e t (Nat.le_refl _)) (-z-↑n).toNat
  change frame x t (-↑(n+(-z-↑n).toNat:Nat))=frame y t _ at b
  rwa [show (-↑(n+(-z-↑n).toNat:Nat):Int)=z by omega] at b

theorem Trail.transfer (e : Trail x y n t) (u : ¬Mark.present (frame y r) m)
    (f : n+2*(r-t)≤m) : ¬Mark.present (frame x r) m := by
  intro a
  apply u
  intro i l
  change West (frame y r) m i=_
  rw [←e.spread f]
  exact a i l

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
