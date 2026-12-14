import Rule30.DiamondReload

/-!
For raw input bits on the high sites and zeros on the low sites,
the physical rewrite at 109 is high exactly at the first zero.
The complement at 110 controls the next write. After a zero, all
later high sites skip the formerly active write.
-/
namespace Rule30.Diamond
open Diagonal.Packets
open Ground (right)

def stream (b : Nat → Bool) : Program := fun i => (false,b i)

def complete (b : Nat → Bool) (k : Nat) := eval (stream b) true k

theorem accumulate (b : Nat → Bool) (k : Nat) :
    complete b (k+1)=(complete b k && b k) := by
  rw [complete,eval]
  change act (false,b k) (complete b k)=_
  cases complete b k <;> simp [act]

theorem leading (b : Nat → Bool) (k : Nat) :
    complete b k=true ↔ ∀ i<k,b i=true := by
  induction k with
  | zero => simp [complete,eval]
  | succ k ih =>
    rw [accumulate,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,d⟩ i hi
      by_cases e : i=k
      · rwa [e]
      exact a i (by omega)
    intro h
    exact ⟨fun i hi => h i (by omega),h k (by omega)⟩

def report (b : Nat → Bool) (k : Nat) :=
  run (seed (stream b) true) (clock k+109) (index k+20)

theorem signal (b : Nat → Bool) (k : Nat) :
    report b k=(complete b k && !b k) := by
  have a := (program (stream b) true k).target
  rw [right,show ray k-89+↑(clock k+109:Nat)=index k+20 by rw [position];omega] at a
  change report b k=rewrite (complete b k) false (updated (complete b k) (b k)) at a
  rw [a]
  cases complete b k <;> cases b k <;> rfl

theorem first_zero (b : Nat → Bool) (k : Nat) :
    report b k=true ↔ (∀ i<k,b i=true) ∧ b k=false := by
  rw [signal,Bool.and_eq_true,leading,Bool.not_eq_true']

theorem single_report (b : Nat → Bool) (i j : Nat)
    (u : report b i=true) (v : report b j=true) : i=j := by
  obtain ⟨a,c⟩ := (first_zero b i).mp u
  obtain ⟨d,e⟩ := (first_zero b j).mp v
  by_cases lt : i<j
  · rw [d _ lt] at c; exact False.elim (Bool.noConfusion c)
  by_cases gt : j<i
  · rw [a _ gt] at e; exact False.elim (Bool.noConfusion e)
  omega

theorem use_report (b : Nat → Bool) (k : Nat) :
    run (seed (stream b) true) (clock k+110) (index k+21)=(!report b k) ∧
    complete b (k+1)=(complete b k && !report b k) := by
  have a := program (stream b) true k
  have h := a.target
  have v := a.returnBit
  rw [right,show ray k-89+↑(clock k+109:Nat)=index k+20 by rw [position];omega] at h
  rw [right,show ray k-89+↑(clock k+110:Nat)=index k+21 by rw [position];omega] at v
  refine ⟨v.trans (congrArg Bool.not h.symm),?_⟩
  rw [accumulate,signal]
  cases complete b k <;> cases b k <;> rfl

theorem inhibit (b : Nat → Bool) (i j : Nat)
    (u : report b i=true) (lt : i<j) :
    let r := seed (stream b) true
    right r (clock j) (ray j+73)=false ∧
    right r (clock j+48) (ray j-1)=right r (clock j+47) (ray j-1) := by
  have e : complete b j=false := by
    cases eq : complete b j
    · rfl
    have a := (leading b j).mp eq i lt
    rw [((first_zero b i).mp u).2] at a;exact False.elim (Bool.noConfusion a)
  have t := program (stream b) true j
  change eval (stream b) true j=false at e
  rw [e] at t
  exact ⟨t.control,t.command.trans (by simpa [updated] using t.oldHigh.symm)⟩

def constant : Program := fun _ => idle

theorem stays (k : Nat) (c : Bool) : eval constant c k=c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eval,ih];cases c <;> rfl

theorem constant_step (k : Nat) :
    Step (seed constant true) (clock k) (ray k) true idle := by
  have h := program constant true k
  rw [stays] at h
  exact h

end Rule30.Diamond
