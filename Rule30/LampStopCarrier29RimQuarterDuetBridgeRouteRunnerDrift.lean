import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerOnset

/-! Silent passage over arithmetic programs. A return
of western stock after an integral number of quiet cycles gives an
explicit spatial period starting at the first raw symbol. -/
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
set_option maxRecDepth 2600
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (West carrier preload prep)
variable {s t v : RingScan.Tape} {p q w m k l r j d i : Nat}

def Crossing (s t : RingScan.Tape) (m k : Nat) := ∀{x n},2≤n → West x n=s → Quiet x n 0 →
  West (frame x k) (n+m)=t ∧ Quiet (frame x k) (n+m) 0

theorem Crossing.thenRun (a : Crossing s t m k) (b : Crossing t v r l) :
    Crossing s v (m+r) (k+l) := by
  intro x n h e f
  have y := a h e f
  rw [Ruler.add,←Nat.add_assoc]
  exact b (by omega) y.1 y.2

theorem Crossing.tile (a : Pass w m 0 q) (e : (q+k)%29=0) (t : RingScan.Tape) :
    Crossing (prep w m (carrier q k) t) t m k := by
  intro x n h y f
  have u : Strip x n m w := by
    rw [Strip,y]
    exact fun _ l => if_pos l
  have d := a.silent u f
  have z := Rearm.release (n:=n+m) (by omega)
    (Before.seen (p:=q) (t:=k) (fun i _ => d i)) (Rearm.farther y)
  rw [show (carrier q k).length=k by simp [carrier]] at z
  exact ⟨z,later d e⟩

theorem Crossing.pad (t : RingScan.Tape) : Crossing (Pilot.pad t) t 1430 976 := by
  intro x n h g f
  have a : Strip x n 715 (Carrier29.word false 0) := by
    rw [Strip,g]
    exact fun _ l => if_pos l
  have y : West x (n+715)=prep (Carrier29.word false 5) 715 (carrier 10 976) t := by
    rw [dropWest,g,Pilot.pad,Rec.tail]
  have b : Strip x (n+715) 715 (Carrier29.word false 5) := by
    rw [Strip,y]
    exact fun _ l => if_pos l
  have d := secondPass.silent b (firstPass.silent a f)
  have z := Rearm.release (n:=n+715+715) (by omega)
    (Before.seen (p:=10) (t:=976) (fun i _ => d i)) (Rearm.farther y)
  rw [show (carrier 10 976).length=976 by simp [carrier],Nat.add_assoc n] at z
  rw [Nat.add_assoc n] at d
  exact ⟨z,later d (by decide)⟩

theorem Crossing.front (t : RingScan.Tape) : Crossing (Pilot.setup true t) t 2075 1464 :=
  thenRun (pad (Pilot.load true t)) (tile pilotPass (k:=488) (by decide) _)

theorem Crossing.ops (u : List Op) (s : RingScan.Tape) :
    Crossing (Feedback.load u s) s (rays u) (ticks u) := by
  induction u with
  | nil =>
    intro x n l h f
    rw [ticks,Ruler.origin]
    exact ⟨h,f⟩
  | cons c u ih =>
    cases c with
    | write b => exact thenRun (tile (Logic.pass b) (k:=573) (by decide) _) ih
    | charge => exact thenRun (tile usePass (k:=344) (by decide) _) ih

theorem Crossing.install (u : List Op) (s : RingScan.Tape) :
    Crossing (Product.install u s) s (width u) (time u) :=
  thenRun (thenRun (front _) (ops u (Feedback.close s)))
    (tile releasePass (k:=144) (by decide) _)

theorem Crossing.repeat (a : Crossing s s m k) (j : Nat) :
    Crossing s s (m*j) (k*j) := by
  induction j with
  | zero =>
    intro x n _ e f
    rw [Nat.mul_zero,Nat.mul_zero,Ruler.origin]
    exact ⟨e,f⟩
  | succ j ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.thenRun a

/-- The startup preload covers six ticks. The same argument works
for any number of complete quiet cycles of the returning circuit. -/
theorem Crossing.spatial (a : Crossing s s m k) (f : Safe 0 s 0) :
    drop (Wall.supplyAt 0 s) (m*29)=Wall.supplyAt 0 s := by
  obtain ⟨x,h,b⟩ := mock (Wall.supplyAt 0 s) 23
  have z := Rearm.release (s:=s) (n:=2) (by decide)
    (Before.seen (p:=23) (t:=6) (fun i _ => b i)) h
  rw [show (carrier 23 6).length=6 by simp [carrier]] at z
  have g := a.repeat 29 (by decide) z (later b (by decide))
  have v := idlePeriod (n:=2) (by decide) b (by rw [h];exact (f.pre (p:=23) (k:=6) (by decide)).fixed)
    0 (k+1)
  rw [Nat.zero_add,Ruler.origin,h] at v
  have e := Rearm.move (n:=2+m*29) (by omega)
    (Before.seen (p:=0) (t:=23) (fun i _ => g.2 i))
  have r := Rearm.move (n:=2) (by decide)
    (Before.seen (p:=0) (t:=23) (fun i _ => later b (t:=6) (by decide) i))
  rw [g.1,←Ruler.add,←Ruler.add] at e
  rw [z,←Ruler.add] at r
  rw [show (carrier 0 23).length=23 by simp [carrier]] at e r
  rw [show 6+(k*29+23)=29*(k+1) by omega,dropWest,v,←r] at e
  have u := idlePeriod (n:=2) (by decide) b (by rw [h];exact (f.pre (p:=23) (k:=6) (by decide)).fixed)
    0 1
  rw [Nat.zero_add,Ruler.origin,h] at u
  exact e.trans u

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
