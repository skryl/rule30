import Rule30.CyclicScanBobbinCircuitRun

/-! Command accounting for side-by-side and sequential neutral sweeps. This includes every delay contributed by the generated binary tapes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

/-- Cost of all *generated* queues through sweep n. This excludes
the starting input and includes the entire last output. -/
def spent (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => spent s n + (children (turns s n).ones).length

theorem spent.add (s : State) (k n : Nat) :
    spent s (k+n)=spent s k+spent (turns s k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,spent,ih,turns.add,spent,Nat.add_assoc]

theorem consumed (w : Word) (n : Nat) :
    stamp w (n+1)=w.length+spent (scan 0 w) n := by
  induction n with
  | zero =>
    change 0+w.length=w.length+0
    omega
  | succ n ih =>
    have h : line source w (stamp w (n+1))=children (turns (scan 0 w) n).ones := by
      rw [stamp,produced,exact]
    rw [stamp,h,ih,spent,Nat.add_assoc]

def paid (n : Nat) (u : Tape) := spent ⟨0,u⟩ n

theorem paid.step (n : Nat) (u : Tape) (h : (send 0 u).write=0) :
    paid (n+1) u=(children u).length+paid n (send 0 u).ones := by
  have e : turns ⟨0,u⟩ 1=⟨0,(send 0 u).ones⟩ :=
    congrArg (fun x => State.mk x (send 0 u).ones) h
  rw [paid,Nat.add_comm n,spent.add,e,paid]
  simp [spent,turns]

variable {u v x y : Tape} {k n : Nat}

theorem Runs.costAppend (a : Runs k u v) (b : Runs k x y) :
    paid k (u++x)=paid k u+paid k x := by
  induction k generalizing u x with
  | zero => rfl
  | succ k ih =>
    rw [Runs] at a b
    have h := send.append 0 u x
    rw [a.1] at h
    have r : (send 0 (u++x)).write=0 := by rw [h]; exact b.1
    rw [paid.step _ _ r,paid.step _ _ a.1,paid.step _ _ b.1,h,pre,
      children,List.flatMap_append,List.length_append,←children,←children]
    rw [ih a.2 b.2]
    omega

theorem Runs.costChain (a : Runs k u v) (n : Nat) :
    paid (k+n) u=paid k u+paid n v := by
  rw [paid,spent.add,a.done,paid,paid]

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
