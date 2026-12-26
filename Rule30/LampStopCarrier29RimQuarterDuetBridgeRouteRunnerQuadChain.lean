import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadShield

/-! Protect each additional destination over
all intervening quartets. Every true NOR reaches a fresh stationary
receiver as its first occurrence. -/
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
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
variable {x : Row} {s : RingScan.Tape} {v : Plan} {n k t i d j : Nat} {b : Bool}

def age (b : Bool) := 5390+29*b.toNat
def lag (b : Bool) := 1943-29*b.toNat

theorem total (b : Bool) : age b+lag b=7333 := by cases b <;> decide

theorem pass (h : Machine x n 0 (cell b s)) (f : ∀r,Safe 0 s r) (d : Nat) :
    Clean x n (lag b+d) (age b) := by
  intro r e
  have u : 1914≤lag b := by cases b <;> decide
  have z : age b≤5419 := by cases b <;> decide
  exact protect h f (by omega) r (by omega)

theorem crossing (h : Machine x n 0 (feed v i)) (d : Nat) :
    Clean x n (7714+d) 21618 := by
  rw [unfoldFeed] at h
  let a := (v i).1
  let b := (v i).2
  have f := safe v (i+1)
  have g := SafeAll f (!b)
  have u := SafeAll g (!a)
  have y := SafeAll u b
  have p := shot h y
  have q := shot p u
  have r := shot q g
  have z := (pass r f d)
  have w := (pass q g (lag (!b)+d)).add z (by rw [←Nat.add_assoc,total])
  have m := (pass p u (lag (!a)+(lag (!b)+d))).add w (by rw [←Nat.add_assoc,total])
  have l := (pass h y (lag b+(lag (!a)+(lag (!b)+d)))).add m (by rw [←Nat.add_assoc,total])
  change Clean x n (lag a+(lag b+(lag (!a)+(lag (!b)+d))))
    (age a+(age b+(age (!a)+age (!b)))) at l
  rw [show lag a+(lag b+(lag (!a)+(lag (!b)+d)))=7714+d by
        cases a <;> cases b <;> simp [lag] <;> omega,
      show age a+(age b+(age (!a)+age (!b)))=21618 by cases a <;> cases b <;> decide] at l
  exact l

theorem target (h : Machine x n 0 (feed v i)) (a : (v i).1=false) (b : (v i).2=false) :
    Clean x n 3886 11799 := by
  rw [unfoldFeed,stage,run4,a,b] at h
  have g := SafeAll (safe v (i+1)) true
  have u := SafeAll g true
  have y := SafeAll u false
  have p := shot h y
  have q := shot p u
  have z : Clean (frame (frame x 5390) 5390) (n+7333+7333) 0 1019 :=
    fun _ l => Balance.quiet q l
  exact (pass h y 1943).add ((pass p u 0).add z (by decide)) (by decide)

theorem chain (h : Machine x n 0 (feed v i)) (j : Nat)
    (a : (v (i+j)).1=false) (b : (v (i+j)).2=false) :
    Clean x n (3886+7714*j) (21618*j+11799) := by
  induction j generalizing x n i with
  | zero => exact target h a b
  | succ j ih =>
    have y := again h 1
    rw [Nat.mul_one,Nat.mul_one] at y
    rw [show i+(j+1)=i+1+j by omega] at a b
    have z := (crossing h (3886+7714*j)).add (ih y a b) (by omega)
    rw [show 3886+7714*(j+1)=7714+(3886+7714*j) by omega,
        show 21618*(j+1)+11799=21618+(21618*j+11799) by omega]
    exact z

theorem mark (h : Machine x n 0 (feed v i)) (j : Nat)
    (a : (v (i+j)).1=false) (b : (v (i+j)).2=false) :
    Tile.Mark.present (frame x (21618*j+11799)) (n+29332*j+14666+1492) := by
  have y := (added (again h j)).2.2.2
  rw [a,b] at y
  have g := Balance.alarm (b:=!(v (i+j)).1) (c:=!(v (i+j)).2) (s:=feed v (i+j+1)) y
  rw [←Ruler.add,←Ruler.add] at g
  exact g

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
