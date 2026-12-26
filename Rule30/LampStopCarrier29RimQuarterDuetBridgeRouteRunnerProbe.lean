import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerPerpetual

/-! A raw zero drives a programmable chain. The two
output wires give zero AND NAND and zero AND AND. In the positive
case both are quiet at the query, then fire at the true count date. -/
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
set_option maxRecDepth 8500
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West)

variable {x : Row} {s : RingScan.Tape} {a p q : Bool} {n k i : Nat} {u v : List Op}

theorem loadAppend (u v : List Op) (s : RingScan.Tape) :
    Feedback.load (u++v) s=Feedback.load u (Feedback.load v s) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,Feedback.load,Feedback.load,ih]

theorem partialRun (h : Machine x n k (install (u++v) s)) :
    Live (frame x (1464+ticks u)) (n+2075+rays u) (k+cost u true) (eval u true)
      (Feedback.load v (Feedback.close s)) := by
  unfold install at h
  rw [loadAppend] at h
  obtain ⟨_,_,y,w⟩ := Pilot.charges (b:=true)
    (s:=Feedback.load u (Feedback.load v (Feedback.close s))) h
  rw [Ruler.add]
  exact Feedback.pass ⟨by omega,y,w⟩

theorem sample (f : Live x n k a s) (l : i≤k) :
    frame x (29*i) (1-↑n)=(decide (i=k) && !a) := by
  by_cases e : i=k
  · subst i
    simpa using f.bit
  have z := f.pulse.prior (29*i) (by omega)
  rw [clock_congr (u:=0) (by omega),Quad.Pulse.Beat.Toggle.trit] at z
  rw [decide_eq_false e,Bool.false_and]
  exact (show ∀u v : Bool,triple u v=cold → v=false by decide) _ _ z

def lead (p q : Bool) : List Op := [.write true,.write p,.write true,.write q]
def next (p q : Bool) := lead p q ++ [.write true]
def direct (p q : Bool) := next p q ++ [.write true,.charge]

theorem schedule (p q : Bool) :
    cost (direct p q) true=(p&&q).toNat ∧
    time (direct p q)=5390 ∧ width (direct p q)=7333 ∧
    67=cost (direct p q) true+rate p q := by
  cases p <;> cases q <;> decide

def flag (x : Row) (n i : Nat) := frame x (1019+29*i) (-↑(n+1492:Nat))
def nand (x : Row) (n i : Nat) := frame x (3756+29*i) (1-↑(n+5127:Nat))
def both (x : Row) (n i : Nat) := frame x (4329+29*i) (1-↑(n+5890:Nat))

theorem wires (h : Machine x n k (install (direct p q) s)) (l : i≤k) :
    flag x n i=decide (i=k) ∧
    nand x n i=(flag x n i && !(p&&q)) ∧
    both x n i=(flag x n i && (p&&q)) := by
  have b := (update h).1 i l
  change flag x n i=_ at b
  have y : Live (frame x 3756) (n+5127) k (p&&q)
      (Feedback.load [.write true,.write true,.charge] (Feedback.close s)) := by
    have z := partialRun (u:=lead p q) (v:=[.write true,.write true,.charge]) (s:=s) h
    rw [show eval (lead p q) true=(p&&q) by cases p <;> cases q <;> decide,
      show rays (lead p q)=3052 by simp [lead,rays,Op.span],Nat.add_assoc n,show ticks (lead p q)=2292 by simp [lead,ticks,Op.base]] at z
    exact z
  have g := sample y l
  have f := sample y.flip l
  rw [←Ruler.add] at g
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,Nat.add_assoc n,Bool.not_not] at f
  rw [b]
  exact ⟨rfl,g,f⟩

theorem returnBoth (h : Machine x n k (install (direct p q) s)) :
    Machine (frame x 5390) (n+7333) (k+(both x n k).toNat) s := by
  have z := (update h).2
  obtain ⟨a,b,c,_⟩ := schedule p q
  rw [a,b,c] at z
  obtain ⟨e,_,d⟩ := wires h (Nat.le_refl _)
  rw [d,e,decide_eq_true rfl,Bool.true_and]
  exact z

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
