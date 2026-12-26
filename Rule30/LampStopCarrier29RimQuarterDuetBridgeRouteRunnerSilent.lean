import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerShield

/-! The data-independent western stock excludes
the twelve-cell alarm everywhere and at every time under quiet input. -/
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
set_option maxRecDepth 2400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (West carrier preload prep)
variable {x : Row} {s : RingScan.Tape} {n d p q r t : Nat} {u : List Op}

theorem Safe.short (a : Safe p s r) (l : t≤r) : Safe p s t := by
  refine ⟨a.fixed,?_⟩
  intro x n v h b j
  have z := a.clear v h b j
  exact ⟨z.head,fun i e => z.avoid _ (by omega)⟩

theorem Safe.rest (a : Safe 0 s r) (u : List Op) :
    Safe 0 (Feedback.load u (Feedback.close s)) (rays u+(199+r)) := by
  induction u with
  | nil =>
    rw [rays,Nat.zero_add,Feedback.load]
    exact a.tile releasePass (by decide) releaseSafe (k:=144) (by decide)
  | cons c u ih =>
    rw [rays,Nat.add_assoc]
    cases c with
    | write b => exact ih.tile (Logic.pass b) (by decide) (writeSafe b) (k:=573) (by decide)
    | charge => exact ih.tile usePass (by decide) useSafe (k:=344) (by decide)

theorem Safe.extend (a : Safe 0 s r) (u : List Op) : Safe 0 (install u s) (width u+r) := by
  have f := (a.rest u).tile pilotPass (by decide) pilotSafe (k:=488) (by decide)
  have y := (f.tile secondPass (by decide) secondSafe (k:=976) (by decide)).join
    firstPass (by decide) firstSafe
  rw [show 715+(715+(645+(rays u+(199+r))))=width u+r by unfold width;omega] at y
  exact y

theorem idleStock (u : List Op) (d r : Nat) : Safe 0 (supply u d) r := by
  induction r with
  | zero =>
    refine ⟨recurrent u d,?_⟩
    intro x n _ h b t
    have z : Strip x n 715 (Carrier29.word false 0) := by
      rw [Strip,h,returnInstall]
      exact fun _ l => if_pos l
    have y := firstPass.still z (t:=t) (fun i _ => b i)
    have a := Route.small (by decide) (firstSafe ⟨t%29,by omega⟩)
    have g := a.period (s:=0+t) (t:=5+t) (by dsimp;omega) (by dsimp;omega)
    exact ⟨(y.take (by decide : 12≤715)).residue g.initial,by omega⟩
  | succ r ih =>
    rw [returnInstall]
    exact (ih.extend u).short (by unfold width;omega)

theorem Safe.excludes (a : ∀r,Safe p s r) (l : 2≤n) (h : West x n=s)
    (b : Quiet x n p) (t j : Nat) (e : n≤j) : ¬Tile.Mark.present (frame x t) j := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le e
  exact ((a (v+1)).clear l h b t).avoid v (by omega)

theorem shield (a : ∀r,Safe p s r) (l : 2≤n) (h : West x n=s)
    (b : Before x n p t) (v j : Nat) (e : n+2*(v-t)≤j) :
    ¬Tile.Mark.present (frame x v) j := by
  obtain ⟨y,g,f⟩ := mock s p
  let z := Sensor.translate y (↑n-2)
  have u : West z n=s := by
    rw [←g]
    funext i
    change y (-↑(n+i:Nat)+(↑n-2))=y (-↑(2+i:Nat))
    congr 1
    omega
  have d : Quiet z n p := by
    intro i
    rw [←f i,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,Sensor.move,Sensor.move]
    congr 2 <;> omega
  exact (Tile.startTogether (h.trans u.symm) l b d).transfer
    (Safe.excludes a l u d _ _ (by omega)) e

theorem shieldRest (u v : List Op) (d r : Nat) :
    Safe 0 (Feedback.load v (Feedback.close (supply u d))) r :=
  ((idleStock u d r).rest v).short (by omega)

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
