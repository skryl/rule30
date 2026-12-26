import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerStock

/-! An arbitrary nonempty list of threshold-controlled
programs repeats on one orbit. The infinite supply is eventually
periodic in the raw spatial row. Its fixed period bound is large. -/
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
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Feedback
open Rearm (Machine)

def iterate (p : Program) (k : Nat) : Nat → Nat
  | 0 => k
  | j+1 => result p (iterate p k j)

variable {p : Program} {x : Row} {k n u : Nat}

theorem onward (g : p≠[]) (h : Machine x n k (stock p)) (j : Nat) :
    Machine (frame x (duration p*j)) (n+size p*j) (iterate p k j) (stock p) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Ruler.origin,iterate]
    exact h
  | succ j ih =>
    rw [replenish g] at ih
    rw [Nat.mul_succ,Nat.mul_succ,Ruler.add,←Nat.add_assoc,iterate]
    exact through ih

theorem slope (p : Program) : size p≤2*duration p := by
  have h (u : List Op) : rays u≤2*ticks u := by
    induction u with
    | nil => exact Nat.le_refl _
    | cons o u ih =>
      have : o.span≤2*o.base := by cases o <;> decide +revert
      rw [rays,ticks];omega
  induction p with
  | nil => exact Nat.le_refl _
  | cons b p ih =>
    have e : b.test.width≤2*b.test.duration := by cases b.test <;> decide
    have := h b.ops
    rw [size,duration,Block.span,Block.time]
    omega

theorem loopTail (g : p≠[]) (h : Machine (frame x u) n k (stock p)) :
    Diagonal.Packets.Spatial.Repeats x (-↑(n+size p:Nat)) (2^(2*(u+duration p))) := by
  have l := grows g
  have r := slope p
  have c := h
  rw [replenish g] at c
  have f := through c
  rw [←Ruler.add] at f
  apply Diagonal.Packets.Spatial.Determined.repeats
  apply Diagonal.Packets.Spatial.determines (d:=size p) (s:=u) (by omega) (by omega)
  intro i e
  have v := congrFun (f.west.trans h.west.symm) (-i-↑(n+size p:Nat)).toNat
  change frame x (u+duration p) (-↑(n+size p+(-i-↑(n+size p:Nat)).toNat:Nat))=
    frame x u (-↑(n+(-i-↑(n+size p:Nat)).toNat:Nat)) at v
  rw [show (-↑(n+size p+(-i-↑(n+size p:Nat)).toNat:Nat):Int)=i by omega,
    show (-↑(n+(-i-↑(n+size p:Nat)).toNat:Nat):Int)=i+↑(size p) by omega] at v
  exact v

/-- This launch accepts unbounded initial counts with a fixed western
supply. For each fixed L all inputs of length L modulo 203 have the
same absolute phases on the two ends. -/
def loop (L : Nat) (p : Program) := Wall.startFrom L (stock p)

theorem shared (L : Nat) (p : Program) (v w : List Bool) (i : Int) (l : i≤ -2) :
    loop L p v i=loop L p w i := by
  rw [loop,Wall.startFrom,Wall.startFrom,if_pos l,if_pos l]

theorem exterior (L : Nat) (g : p≠[]) :
    let ref := List.replicate L false
    ∃l : Int,∃r : Nat,0<r ∧
      ∀(v : List Bool) (j : Nat),v.length=L+203*j →
      (∀i≤l,loop L p v i=loop L p ref i ∧ loop L p v (i-r)=loop L p v i) ∧
      ∀i : Int,19+↑(715*v.length:Nat)≤i → loop L p v i=Wall.eastern L i := by
  let ref := List.replicate L false
  have h := Wall.launchFrom (L:=L) (j:=0) (stock p) ref (by simp [ref])
  obtain ⟨b,r,y,_,e⟩ := loopTail g h
  refine ⟨-↑(2+size p:Nat)-↑b,r,y,fun v j f =>
    ⟨?_,Wall.rightFrom _ v f⟩⟩
  intro i d
  have z := shared L p v ref i (by omega)
  exact ⟨z,(shared L p v ref (i-r) (by omega)).trans ((e i d).trans z.symm)⟩

theorem testAt (L : Nat) (v : List Bool) {j : Nat} (f : v.length=L+203*j)
    (p q : Program) (d : Test) (u : List Op) (r : Nat) :
    let seq := p++⟨d,u⟩::q
    let k := iterate seq (3416*j+v.count true) r
    let t := Wall.boot L+duration seq*r+(duration p+(Rearm.ticks d.lead+moment d.mode 0))
    let n := 2+size seq*r+size p+Rearm.span d.lead+9727
    run (loop L seq v) t (-↑n+↑t)=d.take (result p k) := by
  have g : p++⟨d,u⟩::q≠[] := by simp
  have y := onward g (Wall.launchFrom _ v f) r
  rw [replenish g] at y
  have z := test d u (p:=p) (q:=q) y
  dsimp only at z
  rw [←replenish g] at z
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc] at z
  exact z

end Feedback

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
