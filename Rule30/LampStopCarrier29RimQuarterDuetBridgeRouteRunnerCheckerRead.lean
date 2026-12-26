import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerContact

/-! Two operand pins, an XOR with the low bit,
and a second gate selecting the computed low bit or the next digit. -/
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
variable {x y : Row} {n k : Nat} {p q : Bool} {s : RingScan.Tape}

def code (p q : Bool) := p.toNat+2*q.toNat
def pins (p q : Bool) (s : RingScan.Tape) := Rec.concat (code p q).testBit 2 s
def choose (p a b : Bool) := if p then b else a
def answer (p q a b : Bool) := !(q ^^ choose p a b)
def high (p q b : Bool) := !(q ^^ (p && b))
def working (p q a b : Bool) := high p q b ^^ (!p || a)
def fst (x : Row) (n : Nat) := x (-↑n)
def snd (x : Row) (n : Nat) := x (-↑(n+1:Nat))

theorem reset (p q : Bool) : advance (wave 4) (code p q)%2^2=code p q := by
  cases p <;> cases q <;> decide +kernel

theorem Output.arrives (a : Output x n k) (g : West x n=pins p q s) :
    fst (frame x (date k)) n=(!p) ∧ snd (frame x (date k)) n=high p q (upper k) := by
  have r : Strip x n 2 (code p q) := by
    intro i h
    rw [g,pins,Rec.concat,if_pos h]
  have u := a.receiver r (p:=4) (by decide) (reset p q) (residue k)
  have far := u 0 (by decide)
  have near := u 1 (by decide)
  unfold fst snd
  change frame x (date k) (-↑n)=_ at far
  change frame x (date k) (-↑(n+1:Nat))=_ at near
  rw [far,near]
  cases p <;> cases q <;> cases upper k <;> decide +kernel

theorem step (x : Row) (n : Nat) (a : Bool)
    (h : trit x n 0=(if a then hot else cold)) :
    fst (frame x 1) n=(fst x n ^^ a) ∧
    snd (frame x 1) n=(snd x n ^^ (fst x n || a)) := by
  unfold fst snd
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Three.drift x 0,Ruler.origin,
    show -↑n+1=(1-↑n:Int) by omega,show -↑n+2=(2-↑n:Int) by omega,
    show -↑(n+1:Nat)+1=(-↑n:Int) by omega,show -↑(n+1:Nat)+2=(1-↑n:Int) by omega]
  cases u : x (1-↑n) <;> cases v : x (2-↑n) <;> cases a <;>
    rw [u,v] at h <;> first | contradiction | rfl | simp [localRule]

theorem Output.push (a : Output x n k) (g : West x n=pins p q s) :
    fst (frame x (date k+1)) n=(!(p ^^ low k)) ∧
    snd (frame x (date k+1)) n=working p q (low k) (upper k) := by
  obtain ⟨u,v⟩ := a.arrives g
  have z := a.active 0 (by cases low k <;> decide)
  have f := step (frame x (date k)) n (low k) (z.trans (by cases low k <;> rfl))
  rw [←Ruler.add,u,v] at f
  refine ⟨f.1.trans ?_,f.2⟩
  cases p <;> cases low k <;> rfl

theorem Output.last (a : Output x n k) :
    snd (frame x (date k+2)) n=
      (snd (frame x (date k+1)) n ^^ fst (frame x (date k+1)) n) := by
  have z := a.active 1 (by cases low k <;> decide)
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add] at z
  have f := (step (frame x (date k+1)) n false (by
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,z];cases low k <;> rfl)).2
  rw [←Ruler.add,Bool.or_false] at f
  exact f

theorem Output.read (a : Output x n k) (g : West x n=pins p q s) :
    snd (frame x (date k+2)) n=answer p q (low k) (upper k) := by
  obtain ⟨u,v⟩ := a.push g
  rw [a.last,u,v]
  cases p <;> cases q <;> cases low k <;> cases upper k <;> rfl
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
