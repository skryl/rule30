import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerExecute

/-! A three-cell detector of the first change on the
moving cut. It uses no tick phase. Its site still depends on time. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
variable {x : Row} {n t : Nat} {p q b : Bool}

def marked (p : Bool) (x : Row) (n : Nat) :=
  fst x n=(!p) ∧ trit x n 0≠warm

theorem switching (h : ∀i<t,trit x n i=turn i) (e : fst x n=p) :
    fst (frame x t) n=(if t%2=0 then p else !p) := by
  induction t with
  | zero => simpa [Ruler.origin]
  | succ t ih =>
    have f := h t (by omega)
    have u := ih (fun i l => h _ (by omega))
    rw [Ruler.add,fst,Three.drift _ 0,Ruler.origin,
      show -↑n+1=(1-↑n:Int) by omega,show -↑n+2=(2-↑n:Int) by omega]
    rw [Quad.Pulse.Beat.Toggle.trit] at f
    have g : (frame x t (1-↑n) || frame x t (2-↑n))=true := by
      cases b : frame x t (1-↑n) <;> cases c : frame x t (2-↑n) <;>
        rw [b,c] at f <;> first | rfl | unfold turn at f;split at f <;> contradiction
    change (fst (frame x t) n ^^ _)=_
    rw [g,u]
    by_cases d : t%2=0
    · rw [if_pos d,if_neg (by omega)];simp
    rw [if_neg d,if_pos (by omega)];simp

theorem quietMark (h : ∀i≤t,trit x n i=turn i) (e : fst x n=p) :
    ¬marked p (frame x t) n := by
  rintro ⟨a,d⟩
  rw [switching (fun i l => h i (by omega)) e] at a
  by_cases v : t%2=0
  · rw [if_pos v] at a
    cases p <;> contradiction
  apply d
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
  exact (h _ (by omega)).trans (if_neg v)

theorem first (w : List Bool) (p q : Bool) :
    let f := fun t => marked p (frame (board w p q true) t) 2021
    f (total w) ∧ ∀i<total w,¬ f i := by
  have e : fst (board w p q true) 2021=p := (installed w p q true).1
  refine ⟨⟨?_,?_⟩,fun i l => quietMark (fun j m => before w _ (by omega)) e⟩
  · unfold board;rw [switching (t:=total w) (fun i l => before w _ l) e,if_neg (by unfold total date age;omega)]
  obtain ⟨_,v⟩ := live w (pins p q (fun _ => false))
  have d := v.first.1
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,←phase,turn,odd,if_neg (by decide)] at d
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
  exact d

theorem dark (w : List Bool) (p q : Bool) (t : Nat) :
    ¬marked p (frame (board w p q false) t) 2021 :=
  quietMark (fun j _ => silent w _ j) (installed _ _ _ _).1
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
