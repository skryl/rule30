import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortOffset

/-! One input pulse selects the western clock and retains an independent
command at the displaced arithmetic result. -/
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
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

variable {x : Row} {n m d : Nat} {a p q : Bool} {s : RingScan.Tape}

theorem early (d m : Nat) (a : Bool) (h : high m a=true) : 168≤lag d m a := by
  have u := (bounds d).1
  unfold lag
  have g : 0<m+a.toNat := of_decide_eq_true h
  cases a <;> simp at * <;> omega

theorem crossing (h : Output x n (code d m a)) (l : 2≤n)
    (g : West x n=prepared (entry s)) :
    Shows (frame x 453) (n+13) (history++[signal (high m a)]) := by
  have u := (armed h l g).2
  cases e : high m a
  · have d : m=0 ∧ a=false := by
      unfold high at e
      cases a <;> simp at e ⊢ <;> omega
    rcases d with ⟨rfl,rfl⟩
    apply u.piece l (v:=Checker.active false)
    · have z := h.active
      rw [(encoding _ _ _).1,(encoding _ _ _).2.2] at z
      simpa [lag] using z
    exact ⟨[],compare.2⟩
  have f := early d m a e
  have b := drive h (p:=0) (j:=13) (by rw [(encoding _ _ _).2.2];omega)
  rw [Nat.mul_zero,Nat.add_zero] at b
  have z := u.visible (by decide) b
  rw [compare.1] at z
  exact z

theorem receive (h : Output x n (code d m a)) (l : 2≤n)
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
    rw [dropWest,(armed h l g).1,entry,Rearm.prep,Rec.tail])
  rw [←Ruler.add,timing] at u
  exact u


def ops (d : Nat) (p q : Bool) := Product.lead p q ++ [.write true,.write true] ++ charges (copies d)
def inlet (d : Nat) (p q : Bool) (s : RingScan.Tape) :=
  install (ops d p q) (source (prepared (entry s)))
def costT (d : Nat) := 5046+344*copies d
def depth (d : Nat) := 6852+481*copies d

theorem plan (d : Nat) (p q : Bool) :
    cost (ops d p q) true=copies d*(p&&q).toNat ∧
    Product.time (ops d p q)=costT d ∧ Product.width (ops d p q)=depth d := by
  obtain ⟨h,r,t⟩ := chargeCount (copies d) (p&&q)
  simp only [ops,Product.lead,Product.time,Product.width,List.cons_append,List.nil_append,
    ticks,rays,Op.base,Op.span,Op.add,Op.output,cost,r,t,Nat.zero_add,costT,depth]
  exact ⟨by cases p <;> cases q <;> exact h,by omega,by omega⟩

theorem gated (h : Machine x n (88*m) (inlet d p q s)) :
    both x n (88*m)=(p&&q) ∧
    Machine (frame x (costT d)) (n+depth d) (code d m (both x n (88*m))) (source (prepared (entry s))) := by
  let v := Op.write true :: Op.write true :: charges (copies d)
  have y := partialRun (u:=Product.lead p q) (v:=v) (s:=source (prepared (entry s))) h
  rw [show eval (Product.lead p q) true=(p&&q) by cases p <;> cases q <;> decide,
    show rays (Product.lead p q)=3052 by simp [Product.lead,rays,Op.span],Nat.add_assoc n,
    show ticks (Product.lead p q)=2292 by simp [Product.lead,ticks,Op.base]] at y
  have f := Product.sample y.flip (Nat.le_refl _)
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,Nat.add_assoc n,Bool.not_not,
    decide_eq_true rfl,Bool.true_and] at f
  have b : both x n (88*m)=(p&&q) := f
  have z := (update (u:=ops d p q) (s:=source (prepared (entry s))) h).2
  obtain ⟨u,v,w⟩ := plan d p q
  rw [u,v,w] at z
  rw [b]
  exact ⟨rfl,z⟩


attribute [local irreducible] Rule30.run Ruler.frame

theorem dual (h : Machine x n (88*m) (inlet d p q s)) :
    let a := both x n (88*m)
    let r := n+depth d+2019
    let b := costT d+976
    a=(p&&q) ∧
    Strip (frame x (b+(453+lag d m a+4))) r 13 (result (shadow d m a) a) ∧
    frame x (b+465) (-↑(r+12:Nat))=high m a ∧ West (frame x (b+465)) (r+13)=s := by
  obtain ⟨e,u⟩ := gated h
  obtain ⟨g,v⟩ := convert u
  have c := delivered g (by omega) v
  have z := receive g (by omega) v
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,(encoding _ _ _).2.2] at c
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc] at z
  exact ⟨e,c,z⟩

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
