import Rule30.SuccinctBalanceSum

/-! Two strips at the instant of the winning sum signal.
The first strip straddles the working gate. The second is the
actual waiting instruction, whose phase we reconstruct from the
quiet prefix up to the first rewrite. -/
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
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
open Rearm (carrier preload)
set_option maxHeartbeats 8500000
set_option maxRecDepth 5200
attribute [local irreducible] Rule30.run
variable {x : Row} {s : RingScan.Tape} {v : Plan} {n i j t d : Nat} {b : Bool}

def pending (b : Bool) := phaseAt (Logic.plate b) 0 26

theorem waiting (l : 2≤n) (f : Before x n 48 445)
    (h : West (frame x 445) n=Logic.apply true (Logic.apply b s))
    (a : Safe 0 (Logic.apply true (Logic.apply b s)) 0) :
    Strip x (n+763) 763 (pending b) := by
  have p := rewind l f
  rw [h] at p
  obtain ⟨y,w,q⟩ := mock (preload (carrier 48 445) (Logic.apply true (Logic.apply b s))) 48
  have u := idlePeriod (n:=2) (by decide) q (by rw [w];exact
    (a.pre (k:=445) (p:=48) (by decide)).fixed) 0 36
  rw [Nat.zero_add,Ruler.origin] at u
  have y₁ := Rearm.release (n:=2) (by decide)
    (Before.seen (p:=48) (t:=445) (fun i _ => q i)) w
  rw [show (carrier 48 445).length=445 by simp [carrier]] at y₁
  have z := Crossing.tile (Logic.pass true) (k:=573) (by decide) (Logic.apply b s)
    (n:=2) (by decide) y₁ (later q (by decide))
  have c : Strip (frame (frame y 445) 573) (2+763) 763 (Logic.plate b) := by
    rw [Strip,z.1]
    exact fun _ r => if_pos r
  have g := (Logic.pass b).still c (t:=26) (fun j _ => z.2 j)
  rw [←Ruler.add,←Ruler.add,show 445+(573+26)=29*36 by decide,
    Strip,dropWest,u,w,←p] at g
  rw [Strip,dropWest]
  exact g

theorem surround (h : Machine x n 0 (third v i)) :
    Strip (frame x 1019) (n+1489) 586 (Pilot.state true) ∧
    Strip (frame x 1019) (n+2838) 763 (pending (!(v i).1)) := by
  let r := cell (!(v i).2) (feed v (i+1))
  let a := !(v i).1
  let s := Feedback.load (direct a true) (Feedback.close r)
  have p : Machine x n 0 (Pilot.setup true s) := h
  have y := boosted (s:=Pilot.load true s) p
  have z := y.2
  rw [Nat.mul_zero,Nat.add_zero] at z
  have g := (Pilot.raised y.1.space z (Pilot.loaded (b:=true) y.1.west)).2.1
  rw [←Ruler.add,Nat.add_assoc n] at g
  refine ⟨g,?_⟩
  have c := Pilot.charges (b:=true) (s:=s) p
  have u := c.2.1 false
  rw [Pilot.tested,Pilot.flip,if_neg (by decide),←Ruler.add] at u
  have w := c.2.2.2
  rw [show 1464=1019+445 by decide,Ruler.add] at w
  have e : Safe 0 s 0 :=
    ((SafeAll (safe v (i+1)) (!(v i).2) 0).rest (direct a true)).short (by omega)
  rw [show n+2838=n+2075+763 by omega]
  exact waiting (by omega) u.prior w e

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
