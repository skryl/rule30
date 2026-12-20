import Rule30.GridRevisitPhaseForkCounterInput

/-!
One Rule 30 orbit operates the conditional increment counter for all
numbers of instructions. A raw cell on the nominal schedule reports
nonzero, and a later tap at the delayed pulse reports its complement.
No bound on the initial number or the subsequent total delay is needed.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Counter
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)

def time (n : Nat) := 11826+22950*n
def count (k : Nat) (v : Program) : Nat → Nat
  | 0 => 270*k
  | n+1 => (v n).next (count k v n)

variable {q : Bits} {k : Nat}

theorem start (v : Program) (h : Delay.Latch.First q k) :
    At (machine q v) 0 11826 (270*k) := by
  rw [At,show 11826+34*(270*k)=11826+9180*k by omega,
    show decide (270*k=0)=tag k by simp [tag];omega]
  exact Fork.active _ _ _ h

theorem reaches (v : Program) (h : Delay.Latch.First q k) (n : Nat) :
    At (machine q v) (ray n) (time n) (count k v n) := by
  induction n with
  | zero => exact start v h
  | succ n ih =>
    rw [count,show ray (n+1)=ray n-30691 by unfold ray;omega,
      show time (n+1)=time n+22950 by unfold time;omega]
    exact (field q v n).block.step ih

theorem orbit (v : Program) (h : Delay.Latch.First q k) (n : Nat) :
    let x := machine q v
    let j := ray n
    let t := time n
    let c := count k v n
    let d := frame x (t+34*c+500) (j-675)
    frame x t j=decide (c≠0) ∧ d=(!frame x t j) ∧
    count k v (n+1)=c+(if d then x (j-18833) else x (j-4058)).toNat := by
  dsimp only
  have a := reaches v h n
  have b := ((field q v n).block.control a).2
  refine ⟨a.raw,b,?_⟩
  rw [count,Cmd.next,Cmd.add,b,a.raw,(field q v n).pins.1,(field q v n).pins.2]
  simp

theorem bound (k : Nat) (v : Program) (n : Nat) :
    270*k≤count k v n ∧ count k v n≤270*k+n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,Cmd.next]
    cases (v n).add (count k v n) <;> simp [Bool.toNat] <;> omega

def inc : Cmd := ⟨true,true⟩
def hold : Cmd := ⟨false,false⟩

theorem grow (k n : Nat) : count k (fun _ => inc) n=270*k+n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih]
    simp [inc,Cmd.next,Cmd.add,Nat.add_assoc]

/-- A fixed 269-slot prologue covers the remainder after a single query. -/
def boot (N : Nat) (v : Program) : Program := fun i =>
  if i<N%270 then inc else if i<269 then hold else v (i-269)
def select (N : Nat) : Bits := fun i => decide (i=N/270)

theorem first (N : Nat) : Delay.Latch.First (select N) (N/270) := by
  exact ⟨decide_eq_true rfl,fun i h => decide_eq_false (by omega)⟩

theorem loaded (N : Nat) (v : Program) : count (N/270) (boot N v) 269=N := by
  have a (i : Nat) (l : i≤269) :
      count (N/270) (boot N v) i=270*(N/270)+min i (N%270) := by
    induction i with
    | zero => simp [count]
    | succ i ih =>
      rw [count,ih (by omega)]
      by_cases e : i<N%270
      · rw [show boot N v i=inc by rw [boot,if_pos e]]
        simp [Cmd.next,Cmd.add,inc]
        omega
      rw [show boot N v i=hold by rw [boot,if_neg e,if_pos (by omega)]]
      simp [Cmd.next,Cmd.add,hold]
      omega
  rw [a 269 (by decide)]
  omega

def execute (N : Nat) (v : Program) : Nat → Nat
  | 0 => N
  | i+1 => (v i).next (execute N v i)

theorem arbitrary (N : Nat) (v : Program) (n : Nat) :
    At (machine (select N) (boot N v)) (ray (269+n)) (time (269+n)) (execute N v n) := by
  have e : count (N/270) (boot N v) (269+n)=execute N v n := by
    induction n with
    | zero => exact loaded N v
    | succ n ih =>
      rw [←Nat.add_assoc,count,ih,execute,show boot N v (269+n)=v n by
        rw [boot,if_neg (by omega),if_neg (by omega),show 269+n-269=n by omega]]
  rw [←e]
  exact reaches _ (first N) _

end Rule30.Grid.Revisit.PhaseCounter.Fork.Counter
