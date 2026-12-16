import Rule30.MovingReelEcho

/-! A different return for the same three literal cells. Both
lower pins are now computed from the old triple. A second mode
changes a transition on the four recurrent states. -/
namespace Rule30.MovingReel
open Routing (Op)
open Routing.Op (LeftEq readied)

structure Register where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

def Register.ok (s : Register) := if s.b then !s.c else !s.a
def Register.answer (s : Register) := rule s.a s.b s.c
def Register.next (s : Register) (m : Bool) : Register :=
  ⟨!s.answer,!s.b || s.c,(s.a ^^ m) && s.b && !s.c⟩

def Register.placed (s : Register) (x : Row) := Holds x s.a s.b s.c

def device (m : Bool) : Op := ⟨14,22,if m then 599136 else 4190583,14⟩
def onward (x : Row) : Row := fun i => run x 14 (i-8)

theorem Register.closed (s : Register) (m : Bool) :
    (s.next m).ok=true := by cases s;decide +revert

theorem Register.distinct (s t : Register) (m : Bool)
    (h : s.ok=true) (g : t.ok=true) (e : s.next m=t.next m) : s=t := by
  cases s;cases t;decide +revert

set_option maxRecDepth 10000 in
set_option maxHeartbeats 25000000 in
theorem device.safe (m : Bool) : (device m).Safe := by
  refine ⟨by change 14≤14;decide,by change 22≤2*14;decide,?_⟩
  cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem device.pass (s : Register) (m : Bool) (h : m=true → s.ok=true) :
    ∀ z : Fin 64, (device m).gate 3 (pins s.a s.b s.c)
      (pins (s.next m).a (s.next m).b (s.next m).c) z.val=true := by
  cases s;decide +revert +kernel

theorem device.turn (m : Bool) (x : Row) : (device m).turn x=onward x := by
  funext i
  change run x 14 (i+14-22)=run x 14 (i-8)
  congr 1
  omega

theorem Register.step {x y : Row} {s : Register} {m : Bool}
    (g : s.placed x) (l : LeftEq x ((device m).load y)) (h : m=true → s.ok=true) :
    LeftEq (onward x) y ∧ (s.next m).placed (onward x) := by
  obtain ⟨r,q⟩ := readied (device.safe m) l
  have a := Op.act (device.safe m) r g (device.pass s m h)
  rw [device.turn] at q a
  exact ⟨q,a⟩

theorem Register.cells {s : Register} {x : Row} (g : s.placed x) :
    x 0=s.c ∧ x 1=(!s.b) ∧ x 2=(!s.a) := by
  cases s with
  | mk a b c =>
    cases a <;> cases b <;> cases c <;>
      exact ⟨(g 0 (by decide)).symm,(g 1 (by decide)).symm,(g 2 (by decide)).symm⟩

end Rule30.MovingReel
