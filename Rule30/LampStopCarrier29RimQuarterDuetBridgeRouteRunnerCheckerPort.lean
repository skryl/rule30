import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerFourBoard

/-! At a common date, the four-digit clock routes the zero test
of the entire sum into one raw pin. Every western cell beyond the pin
is available for a continuation chosen before either summand. -/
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
set_option maxRecDepth 7200
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

variable {x : Row} {n m : Nat} {a : Bool} {s : RingScan.Tape}

/-- Quiet prehistory at the face one ray west of the four-digit clock. -/
def history := emit 13 (ring 12) 4377
def entry (s : RingScan.Tape) := Rearm.prep 4377 13 history s
def high (m : Nat) (a : Bool) := decide (0<m+a.toNat)
def signal (b : Bool) := if b then hot else warm

theorem timing : history.length=12 := by decide +kernel

theorem compare :
    emit 13 (ring 13) 4377=history++[hot] ∧
    Field.Pair.Prime.parts (Checker.active false) (history++[warm]) [] 13 4377=true := by
  constructor <;> decide +kernel

theorem clock (h : Output x n (k m a)) (l : 2≤n)
    (g : West x n=prepared (entry s)) :
    West (frame x 453) n=entry s ∧ Strip (frame x 453) n 13 4377 := by
  have e := Dial.split (k m a)
  have u := Rearm.release l (h.drive (t:=0) (r:=453) (by decide)
    (by rw [e];omega)) (s:=entry s) (by rw [Ruler.origin];exact g)
  rw [Ruler.origin,show (wave 453).length=453 by simp [wave]] at u
  refine ⟨u,?_⟩
  intro i e
  rw [u,entry,Rearm.prep,Rec.concat,if_pos e]

theorem crossing (h : Output x n (k m a)) (l : 2≤n)
    (g : West x n=prepared (entry s)) :
    Shows (frame x 453) (n+13) (history++[signal (high m a)]) := by
  have u := (clock h l g).2
  cases e : high m a
  · have d : m=0 ∧ a=false := by
      unfold high at e
      cases a <;> simp at e ⊢ <;> omega
    rcases d with ⟨rfl,rfl⟩
    apply u.piece l (v:=Checker.active false)
    · exact h.active
    exact ⟨[],compare.2⟩
  have f : 0<m+a.toNat := of_decide_eq_true e
  have b := drive h (p:=0) (j:=13) (by rw [(schedule _ _).2.2];omega)
  rw [Nat.mul_zero,Nat.add_zero] at b
  have z := u.visible (by decide) b
  rw [compare.1] at z
  exact z

theorem receive (h : Output x n (k m a)) (l : 2≤n)
    (g : West x n=prepared (entry s)) :
    frame x 465 (-↑(n+12:Nat))=high m a ∧ West (frame x 465) (n+13)=s := by
  have d := crossing h l g
  have e := d history.length (by simp)
  rw [List.getElem_append_right (by omega)] at e
  simp only [Nat.sub_self,List.getElem_cons_zero] at e
  rw [
    Quad.Pulse.Beat.Toggle.trit,←Ruler.add,timing,show 453+12=465 by decide,
    show 1-↑(n+13:Nat)=(-↑(n+12:Nat):Int) by omega] at e
  constructor
  · cases b : high m a <;> cases v : frame x 465 (-↑(n+12:Nat)) <;>
      cases w : frame x 465 (2-↑(n+13:Nat)) <;> rw [b,v,w] at e <;> first | rfl | contradiction
  have b : Shows (frame x 453) (n+13) history := by
    intro i z
    have f := d i (by simp;omega)
    rw [List.getElem_append_left z] at f
    exact f
  have u := Rearm.release (by omega) b (s:=s) (by
    rw [dropWest,(clock h l g).1,entry,Rearm.prep,Rec.tail])
  rw [←Ruler.add,timing] at u
  exact u

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
