import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadPeriod
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadNext

/-! Uniform protection for a later stationary
receiver as the orbit crosses preceding instructions. Each local
estimate includes the interval between successive boundary cuts. -/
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
variable {x : Row} {s : RingScan.Tape} {v : Plan} {n k t r i d j : Nat} {b : Bool}

def Clean (x : Row) (n d t : Nat) := ∀r<t,
  ¬Tile.Mark.present (frame x r) (n+(473+d+r))

theorem Clean.add {u w z : Nat} (a : Clean x n d t)
    (g : Clean (frame x t) (n+w) z u) (l : t+d=w+z) : Clean x n d (t+u) := by
  intro r e
  by_cases c : r<t
  · exact a r c
  have f := g (r-t) (by omega)
  rw [←Ruler.add,show t+(r-t)=r by omega,
      show n+w+(473+z+(r-t))=n+(473+d+r) by omega] at f
  exact f

theorem SafeAll (h : ∀r,Safe 0 s r) (b : Bool) : ∀r,Safe 0 (cell b s) r :=
  fun r => (safeCell (h r) b).short (by omega)

theorem protectedCut (h : Machine x n k (cell b s)) (f : ∀r,Safe 0 s r)
    (u v : List Op) (a : direct b true=u++v)
    (g : 1464+ticks u≤t) (l : 2075+rays u+2*(t-(1464+ticks u))≤473+d+t) :
    ¬Tile.Mark.present (frame x t) (n+(473+d+t)) := by
  have e : Machine x n k (install (u++v) s) := by rw [←a];exact h
  have z := partialRun e
  have y := shield (fun r => ((f r).rest v).short (by omega)) z.space z.west
    z.pulse.prior (t-(1464+ticks u)) (n+(473+d+t)) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le g] at y
  exact y

theorem protect (h : Machine x n k (cell b s)) (f : ∀r,Safe 0 s r)
    (u : 1914≤d) : Clean x n d 5419 := by
  intro t l
  by_cases z : t≤2387
  · exact shield (SafeAll f b) h.space h.west h.live.prior _ _ (by omega)
  by_cases a : t≤3240
  · exact protectedCut h f [] (direct b true) rfl (by rw [ticks];omega)
      (by rw [ticks,rays];omega)
  by_cases c : t≤4006
  · exact protectedCut h f [.write true,.write b]
      [.write true,.write true,.write true,.write true,.charge] rfl
      (by simp [ticks,Op.base];omega) (by simp [ticks,rays,Op.base,Op.span];omega)
  by_cases e : t≤4772
  · exact protectedCut h f (lead b true) [.write true,.write true,.charge] rfl
      (by simp [lead,ticks,Op.base];omega) (by simp [lead,ticks,rays,Op.base,Op.span];omega)
  by_cases g : t≤5155
  · exact protectedCut h f (next b true) [.write true,.charge] rfl
      (by simp [next,lead,ticks,Op.base];omega)
      (by simp [next,lead,ticks,rays,Op.base,Op.span];omega)
  exact protectedCut h f (next b true ++ [.write true]) [.charge] rfl
    (by simp [next,lead,ticks,Op.base];omega)
    (by simp [next,lead,ticks,rays,Op.base,Op.span];omega)

theorem transit (h : Machine x n k (cell b s)) (f : ∀r,Safe 0 s r)
    (l : 66≤k) (g : 3886≤d) : Clean x n d 7333 :=
  fun _ e => shield (SafeAll f b) h.space h.west h.live.prior _ _ (by omega)

theorem charged (h : Machine x n (266*(k+1)) (feed v i)) (e : 3886≤d) :
    Clean x n d 29332 := by
  rw [unfoldFeed] at h
  have f := safe v (i+1)
  have g := SafeAll f (!(v i).2)
  have a := SafeAll g (!(v i).1)
  have y := SafeAll a (v i).2
  have b := debitCell h (y 0).fixed (by omega)
  have c := debitCell b (a 0).fixed (by omega)
  have u := debitCell c (g 0).fixed (by omega)
  have p := transit h y (by omega) e
  have q := transit b a (by omega) e
  have r := transit c g (by omega) e
  have z := transit u f (by cases (v i).1 <;> simp <;> omega) e
  exact p.add (q.add (r.add z rfl) rfl) rfl

theorem saved (h : Machine x n (266*k) (feed v i)) (e : 3886≤d)
    (a : Clean (frame x (29332*k)) (n+29332*k) d t) : Clean x n d (29332*k+t) := by
  induction k generalizing x n i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,Ruler.origin] at a
    simpa using a
  | succ k ih =>
    rw [show 29332*(k+1)=29332+29332*k by omega,Ruler.add,←Nat.add_assoc n] at a
    rw [show 29332*(k+1)+t=29332+(29332*k+t) by omega]
    exact (charged h e).add (ih (debit h) a) rfl

theorem shot (h : Machine x n 0 (cell b s)) (f : ∀r,Safe 0 s r) :
    Machine (frame x (5390+29*b.toNat)) (n+7333) 0 s := by
  have y := cellStep h
  have g := y.live
  rw [Nat.zero_add,show 29*b.toNat=29*b.toNat+29*0 by omega] at g
  rw [Ruler.add]
  exact Rearm.common y.space g (by rw [fixedPeriods (f 0).fixed];exact y.west)

theorem through (h : Machine x n 0 (cell b s)) (f : ∀r,Safe 0 s r)
    (e : 1914≤d) (a : Clean (frame x (5390+29*b.toNat)) (n+7333) j t)
    (l : 5390+29*b.toNat+d=7333+j) : Clean x n d (5390+29*b.toNat+t) :=
  Clean.add (t:=5390+29*b.toNat) (fun r u => protect h f e r (by
    cases b <;> simp at u <;> omega)) a l

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
