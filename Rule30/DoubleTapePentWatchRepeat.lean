import Rule30.DoubleTapePentWatchProgram

/-! Repeated instruction lists have a finite encoding. All initial
states share the two exteriors and the same fixed detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


def repeats (p : Program) (n r : Nat) := 0<r ∧ ∀ i,n≤i → p (i+r)=p i

variable {p : Program} {n r : Nat}

theorem expanded (h : repeats p n r) : Stream.Repeats (stream p) (3*n) (3*r) := by
  refine ⟨by have := h.1;omega,?_⟩
  intro i l
  simp only [stream,show (i+3*r)/3=i/3+r by omega,show (i+3*r)%3=i%3 by omega,
    h.2 (i/3) (by omega)]

def compile (p : Program) (n r : Nat) (initial : List Bool → State) :=
  Stream.compile (stream p) (3*n) (3*r) initial

theorem compiled (h : repeats p n r) (initial : List Bool → State) (w : List Bool) (t : Nat) :
    alarm.fires (run ((compile p n r initial).row w) t) ↔
      ∃ i,t=19698*i ∧ (p i).enabled=true ∧ state p (initial w) i=0 := by
  rw [compile,(expanded h).built]
  exact report _ _ _

theorem budget (p : Program) (n r : Nat) (initial : List Bool → State) (w : List Bool) :
    let c := compile p n r initial
    let t := 19698*(n+r)
    (c.data w).length+c.left.bits.length≤2+t+44+2^(2*t) := by
  have h := Stream.budget (stream p) (3*n) (3*r) initial w
  dsimp only at h
  rw [clock,←Nat.mul_add,←Nat.mul_assoc] at h
  exact h

def repeated (b : Bool) (f : State → State) : Program := fun _ => command b f

theorem forever (b : Bool) (f : State → State) (q : State) (i : Nat) :
    state (repeated b f) q (i+1)=f (state (repeated b f) q i) := by
  rw [step,repeated,command_action]

theorem hits (initial : List Bool → State) (w : List Bool) (t : Nat) :
    alarm.fires (run ((compile (repeated true id) 0 1 initial).row w) t) ↔
      (∃ i, t=19698*i) ∧ initial w=0 := by
  have e (i : Nat) : state (repeated true id) (initial w) i=initial w := by
    induction i with
    | zero => rfl
    | succ i ih => rw [forever,ih];rfl
  rw [compiled (p:=repeated true id) (n:=0) (r:=1) ⟨by decide,fun _ _ => rfl⟩]
  simp only [e,show ∀ j, (repeated true id j).enabled=true from fun _ => rfl,
    true_and,exists_and_right]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
