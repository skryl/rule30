import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanFirst

/-! From the internal gate to the next register. A
diagnostic changes only the live output bit. Its new trajectory
is used to test causality. Taking the change bit false gives
exactly the original orbit throughout. -/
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

def tap (x : Row) (n k : Nat) (e : Bool) :=
  flip (frame x (1019+29*k)) (n+1430) e

def onward (x : Row) (n k : Nat) (e : Bool) := frame (tap x n k e) 445
def next (x : Row) (n k : Nat) (e : Bool) := frame (tap x n k e) 1620

variable {x y : Row} {n k t p : Nat} {b : Bool}

theorem sameAfter (h : West x n=West y n) (l : 2≤n) (a : Before x n p t) (d : Before y n p t) :
    West (frame x t) n=West (frame y t) n := by
  have v := agreement h l a.seen d.seen
  rw [show (Rearm.carrier p t).length=t by simp [Rearm.carrier]] at v
  exact v t (Nat.le_refl t)

theorem untouched (x : Row) (n k : Nat) (e : Bool) :
    West (tap x n k e) (n+2075)=West (tap x n k false) (n+2075) := by
  cases e
  · rfl
  funext i
  change flip _ _ true (-↑(n+2075+i:Nat))=_
  rw [flip,if_pos rfl,if_neg (by omega)]
  rfl

theorem usual (x : Row) (n k : Nat) :
    onward x n k false=frame x (1464+29*k) := by
  rw [onward,tap,flip,if_neg (by decide),←Ruler.add]
  rw [show 1019+29*k+445=1464+29*k by omega]

theorem Ready.stock (g : Ready x n k b) (e : Bool) :
    West (onward x n k e) (n+2075)=West (frame x (1464+29*k)) (n+2075) := by
  rw [←usual x n k]
  exact sameAfter (untouched _ _ _ _) (by omega)
    (p:=48) (g.diagnostic e).prior (g.diagnostic false).prior

theorem Ready.flag (g : Ready x n k b) (e : Bool) :
    Pair.Signal (onward x n k e) (n+2075) 0 0 (some (b ^^ e)) :=
  ⟨rfl,by omega,by rw [Ruler.origin]; exact (g.diagnostic e).active⟩

theorem Cell.normal (h : Cell x n b) (g : Ready x n k b) :
    Strip (frame x (1464+29*k)) (n+2075) 951 Pay.stock ∧
    Carrier29.Slot (frame x (1464+29*k)) (n+3026) false 9 := by
  have y := h.part (i:=2075) (m:=951) (by decide)
  have z := rearPass b
  have a : Before x (n+3026) 24 (1464+29*k) := z.carries y g.live.prior
  have c : Packed (frame x (1464+29*k)) (n+3026) 9 [false] :=
    period (Carrier29.quiet (w:=[false]) ⟨h.pads.2,trivial⟩ a) (by omega)
  refine ⟨z.ready y g.live.prior ?_,c.1⟩
  rw [show (1464+29*k)%29=1464%29 by omega]
  exact (positions b).2

theorem Cell.post (h : Cell x n b) (g : Ready x n k b) (e : Bool) :
    Arrival (onward x n k e) (n+3741) 14 (1175+29*(b ^^ e).toNat) := by
  obtain ⟨q,r⟩ := h.normal g
  have v : Strip (onward x n k e) (n+2075) 951 Pay.stock := by
    rw [Strip,g.stock e]
    exact q
  have a := Pay.pass (by omega) (g.flag e) v Pay.fits (by decide +kernel) (by decide)
  have d : Carrier29.Slot (onward x n k e) (n+3026) false 9 := by
    have w := farther (g.stock e) (m:=n+3026) (by omega)
    intro i l
    exact (congrFun w i).trans (r i l)
  have z := a.next (by omega) d
  rw [show 0+Pay.age (b ^^ e)+charge false=1175+29*(b ^^ e).toNat by
    rw [show charge false=488 by decide];unfold Pay.age;omega] at z
  exact z

theorem Cell.release (h : Cell x n b) (g : Ready x n k b) (e : Bool) :
    Arrival (next x n k e) (n+3741) 0 (29*(b ^^ e).toNat) ∧
    West (next x n k e) (n+3741)=West (frame x (29*(k+91))) (n+3741) := by
  have a := h.post g e
  have y := h.post g false
  have w := (g.stock e).trans (g.stock false).symm
  have f := sameAfter (farther w (m:=n+3741) (by omega)) (p:=14) (t:=1175)
    (by omega) (fun i l => a.prior i (by omega)) (fun i l => y.prior i (by omega))
  rw [usual,←Ruler.add x,show 1464+29*k+1175=29*(k+91) by omega] at f
  have z := And.intro (Rearm.ready a) f
  rw [onward,←Ruler.add] at z
  exact z

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
