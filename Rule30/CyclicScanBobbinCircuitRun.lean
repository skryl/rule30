import Rule30.ForwardLoomBobbinDrive

/-! Neutral sweeps of Bobbin's five-residue FIFO. Synchronization of each intermediate cursor permits side-by-side composition. A fixed inverse substitution delays any constant word by any number of sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

/-- All intermediate boundaries are at cursor zero. This is stronger
than requiring cursor zero only after the last sweep. -/
def Runs : Nat → Tape → Tape → Prop
  | 0,u,v => u=v
  | k+1,u,v => (send 0 u).write=0 ∧ Runs k (send 0 u).ones v

variable {k m : Nat} {u v x y : Tape}

theorem Runs.step (h : send 0 u=⟨0,v⟩) : Runs 1 u v := by
  rw [Runs,h,Runs]
  exact ⟨rfl,rfl⟩

theorem Runs.neutral (k : Nat) : Runs k [] [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨rfl,ih⟩

theorem Runs.append (a : Runs k u v) (b : Runs k x y) : Runs k (u++x) (v++y) := by
  induction k generalizing u x with
  | zero =>
    rw [Runs] at a b ⊢
    rw [a,b]
  | succ k ih =>
    rw [Runs] at a b ⊢
    rw [send.append,a.1]
    exact ⟨b.1,ih a.2 b.2⟩

theorem Runs.chain (a : Runs k u v) (b : Runs m v y) : Runs (k+m) u y := by
  induction k generalizing u with
  | zero =>
    rw [Runs] at a
    rwa [Nat.zero_add,a]
  | succ k ih =>
    rw [Runs] at a
    rw [Nat.succ_add,Runs]
    exact ⟨a.1,ih a.2⟩

theorem Runs.done (a : Runs k u v) : turns ⟨0,u⟩ k=⟨0,v⟩ := by
  induction k generalizing u with
  | zero =>
    rw [Runs] at a
    rw [turns,a]
  | succ k ih =>
    rw [Runs] at a
    rw [Nat.add_comm,turns.add]
    have h : turns ⟨0,u⟩ 1=⟨0,(send 0 u).ones⟩ := by
      change send 0 u=_
      exact congrArg (fun z => State.mk z (send 0 u).ones) a.1
    rw [h]
    exact ih a.2

def earlier (r : Digit) : Tape := [[0],[2],[1],[3,3,3,0,3,3],[3,3,3,3,0,3]][r.val]!

theorem early (r : Digit) : Runs 1 (earlier r) [r] :=
  Runs.step (by decide +revert +kernel)

theorem earlierAll (u : Tape) : Runs 1 (u.flatMap earlier) u := by
  induction u with
  | nil => exact Runs.neutral _
  | cons r u ih => exact (early r).append ih

def lift : Nat → Tape → Tape
  | 0,u => u
  | k+1,u => (lift k u).flatMap earlier

theorem delayed (k : Nat) (u : Tape) : Runs k (lift k u) u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lift,Nat.add_comm]
    exact (earlierAll _).chain ih

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
