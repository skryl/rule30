import Rule30.DoubleRelayBobbinWeaveRun

/-! The two output words for a source symbol appear in opposite
halves of a branch. The first spacer exchanges the live and quiet
halves. The last spacer, if present, restores the incoming bit.
No output choice or future phase is used to construct the program. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Machine
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem printed (m : Machine) (q : Bool) (u : Word) (t : Script) :
    scan m.compile q (u.map some++t)=
      let z := scan m.compile q t
      (z.1,(if q then [] else u)++z.2) := by
  induction u with
  | nil => cases q <;> simp
  | cons b u ih =>
    rw [List.map_cons,List.cons_append,scan,ih]
    cases q <;> rfl

theorem block (m : Machine) (p q a : Bool) (t : Script) :
    scan m.compile q (m.route p a++t)=
      let z := scan m.compile (q ^^ m.delta p a) t
      (z.1,m.out p q a++z.2) := by
  simp only [route,List.append_assoc,List.cons_append,List.nil_append,printed,scan]
  cases q <;> cases e : m.delta p a <;> simp [scan,e]

theorem routed (m : Machine) (p q : Bool) (u : Word) :
    scan m.compile q (u.flatMap (m.route p))=m.walk p q u := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => rw [List.flatMap_cons,block,walk,ih]

theorem exactly (m : Machine) (s : State) : Weave.turn m.compile s=m.turn s :=
  m.routed _ _ _

theorem simulated (m : Machine) (s : State) (k : Nat) :
    Weave.state m.compile s k=m.state s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Weave.state,ih,exactly,state]

theorem reached (m : Machine) (s : State) (k : Nat) :
    iterateSource CTS.next (start m.compile s) (clock m.compile s k)=start m.compile (m.state s k) := by
  rw [Weave.reached,simulated]

theorem terminal (m : Machine) (s : State) :
    Stops m.compile s ↔ ∃k,(m.state s k).2=[] := by
  simp only [Weave.terminal,simulated]

end Rule30.DoubleRelay.Bobbin.Weave.Machine
