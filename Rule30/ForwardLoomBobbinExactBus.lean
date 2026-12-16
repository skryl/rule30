import Rule30.ForwardLoomBobbinExactSlot

/-! A shared binary write phase is read by every slot. The last
slot supplies the next phase. All earlier slots retain just the
chosen subprogram. The controller restores the shared starting
position between the fourth and fifth sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Exact
open HiddenTile.Ivy.Fifo (Word)
open Action (Gate answers)

def bank (i : Nat) (v : Word) : List Gate → Tape
  | [] => []
  | g::gs => bank (i+1) v gs++node i (fun u=>g (v++u))

theorem bank.join (i : Nat) (v : Word) (gs hs : List Gate) :
    bank i v (gs++hs)=bank (i+gs.length) v hs++bank i v gs := by
  induction gs generalizing i with
  | nil => simp [bank]
  | cons g gs ih =>
    rw [List.cons_append,bank,ih,List.length_cons,bank,List.append_assoc,
      show i+1+gs.length=i+(gs.length+1) by omega]

theorem bank.width (i : Nat) (v w : Word) (gs hs : List Gate) (e : gs.length=hs.length) :
    (bank i v gs).length=(bank i w hs).length := by
  induction gs generalizing i hs with
  | nil => cases hs with
    | nil => rfl
    | cons => contradiction
  | cons g gs ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      rw [bank,bank,List.length_append,List.length_append,node.length,node.length,
          ih _ hs (by simpa using e)]

theorem bank.advance (i : Nat) (v : Word) (gs : List Gate) (b : Bool) :
    Emit b 0 (bank (i+1) v gs) (hold (bank i (v++[b]) gs)) := by
  induction gs generalizing i with
  | nil => exact ⟨[],passes.empty _ _,rfl⟩
  | cons g gs ih =>
    rw [bank,bank]
    have e := node.advance i (fun u=>g (v++u)) b
    have f : (fun u=>g (v++b::u))=(fun u=>g (v++[b]++u)) := by
      funext u;rw [List.append_assoc];rfl
    rw [f] at e
    exact (ih (i+1)).join e

theorem bank.fire (v : Word) (g : Gate) (gs : List Gate) (b : Bool) :
    Emit b 0 (bank 0 v (g::gs))
      ⟨phaseOf (g (v++[b])),bank 0 (v++[b]) gs⟩ := by
  rw [bank]
  have h := (bank.advance 0 v gs b).join (node.fire (fun u=>g (v++u)) b)
  simpa [hold,event] using h

structure Ends where
  low : State
  high : State

def Ends.pick (z : Ends) (x : Bool) := if x then z.high else z.low

def arm (s : State) := branch 1 3 s s

theorem arm.ok (s : State) (b : Bool) : Emit b (phaseOf b) (arm s) s := by
  cases b <;> exact branch.ok 1 3 s s _

def control (z : Ends) : Nat → Tape
  | 0 => five++branch 1 3 z.low z.high
  | n+1 => five++arm (hold (control z n))

def machine (z : Ends) (v : Word) (gs : List Gate) (b : Bool) :=
  State.mk (phaseOf b) (control z gs.length++bank 0 v gs)

theorem leading (z : Ends) (v : Word) (gs : List Gate) (b : Bool) :
    ∃ys,(machine z v gs b).ones=0::ys := by
  rw [machine]
  cases gs with
  | nil => exact ⟨_,rfl⟩
  | cons g gs => exact ⟨_,rfl⟩

theorem finish (z : Ends) (v : Word) (b : Bool) :
    turns (machine z v [] b) 5=z.pick b := by
  have a := (branch.ok 1 3 z.low z.high b).afterQuiet (five.ok b)
  rw [machine,bank,List.append_nil]
  exact a.apply

theorem fire (z : Ends) (v : Word) (g : Gate) (gs : List Gate) (b : Bool) :
    turns (machine z v (g::gs) b) 5=machine z (v++[b]) gs (g (v++[b])) := by
  have a := (arm.ok (hold (control z gs.length)) b).afterQuiet (five.ok b)
  exact (a.join (bank.fire v g gs b)).apply

theorem evaluate (z : Ends) (v : Word) (gs : List Gate) (b : Bool) :
    turns (machine z v gs b) (5*(gs.length+1))=
      z.pick ((b::answers (v++[b]) gs).getLast?.getD false) := by
  induction gs generalizing v b with
  | nil => exact finish _ _ _
  | cons g gs ih =>
    rw [List.length_cons,show 5*(gs.length+1+1)=5+5*(gs.length+1) by omega,
        turns.add,fire,ih,answers]
    rfl

theorem positions (z : Ends) (v : Word) (gs : List Gate) (b : Bool) (i : Nat)
    (l : i<(b::answers (v++[b]) gs).length) :
    let s := turns (machine z v gs b) (5*i)
    (∃ys,s.ones=0::ys) ∧ s.write=phaseOf ((b::answers (v++[b]) gs)[i]) := by
  induction gs generalizing i v b with
  | nil =>
    have h : i=0 := by change i<1 at l;omega
    subst i
    exact ⟨leading _ _ _ _,rfl⟩
  | cons g gs ih =>
    cases i with
    | zero => exact ⟨leading _ _ _ _,rfl⟩
    | succ i =>
      dsimp only
      rw [show 5*(i+1)=5+5*i by omega,turns.add,fire]
      exact ih (v++[b]) (g (v++[b])) i (by simpa [answers] using l)

end Rule30.ForwardLoom.Bobbin.Fifo.Exact
