import Rule30.QuickPace

/-!
The data-dependent instruction clock runs for arbitrarily many steps.
The register alone determines the interval. Every state retains its
entire predecessor and the right endpoint grows by that same interval.
-/
namespace Rule30.Quick.Pace

def stateAt (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => advance (stateAt x n)

def date (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => date x n + gap (result (stateAt x n))

variable {x y : Nat}

theorem positive (b : Bool) : 8≤gap b ∧ gap b≤16 := by cases b <;> decide

theorem step (a : Active x) : run (row x) (gap (result x))=row (advance x) := by
  rw [advance]
  cases result x
  · rw [show gap false=8+8 by rfl,run_add,a.1.pass,a.1.next.pass];rfl
  exact a.1.pass

theorem genuine (a : Active x) (n : Nat) :
    Active (stateAt x n) ∧ run (row x) (date x n)=row (stateAt x n) ∧
      8*n≤date x n ∧ date x n≤16*n := by
  induction n with
  | zero => exact ⟨a,rfl,by simp [date],by simp [date]⟩
  | succ n ih =>
    rw [stateAt,date,run_add,ih.2.1,step ih.1]
    have := positive (result (stateAt x n))
    exact ⟨(reset ih.1).1,rfl,by omega,by omega⟩

theorem recurring (a : Active x) (n : Nat) :
    Computes (run (row x) (date x n+1)) := by
  obtain ⟨h,e,_⟩ := genuine a n
  rw [run_add,e]
  exact computes h

theorem interval (a : Active x) (t : Nat) (l : t<gap (result x)) :
    clocked.fires (run (row x) t) ↔ t=1 := by
  cases t with
  | zero => simp [timing a.1]
  | succ t =>
    rw [Nat.add_comm,run_add,show run (row x) 1=input x by rfl,Pace.exact a _ (by omega)]
    omega

theorem hits (a : Active x) (t : Nat) :
    clocked.fires (run (row x) t) ↔ ∃ n, t=date x n+1 := by
  constructor
  · intro p
    suffices ∀ n, t<date x n → ∃ k, t=date x k+1 from
      this (t+1) (by have := (genuine a (t+1)).2.2.1;omega)
    intro n
    induction n with
    | zero => simp [date]
    | succ n ih =>
      intro e
      by_cases l : t<date x n
      · exact ih l
      obtain ⟨r,h,_⟩ := genuine a n
      rw [date] at e
      have q : clocked.fires (run (row (stateAt x n)) (t-date x n)) := by
        rw [←h,←run_add,Nat.add_sub_of_le (by omega)]
        exact p
      have := (interval r _ (by omega)).mp q
      exact ⟨n,by omega⟩
  rintro ⟨n,rfl⟩
  exact (recurring a n).1

theorem injective (a : Active x) (b : Active y) (e : advance x=advance y) : x=y := by
  have kill {z w : Nat} (r : Active z) (s : Active w) (p : result w=false)
      (u : Quick.next z=Quick.next (Quick.next w)) : False := by
    have f : z=Quick.next w := faithful 1 u
    have g := r.2
    rw [f,update s,p] at g
    contradiction
  rw [advance,advance] at e
  split at e <;> split at e
  · exact faithful 1 e
  · exact (kill a b (Bool.eq_false_iff.mpr (by assumption)) e).elim
  · exact (kill b a (Bool.eq_false_iff.mpr (by assumption)) e.symm).elim
  exact faithful 2 e

theorem growth {k : Nat} (h : Watched.Top x k) (n : Nat) :
    Watched.Top (stateAt x n) (k+date x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [stateAt,date,←Nat.add_assoc,advance]
    cases result (stateAt x n)
    · exact grows ih 2
    exact grows ih 1

theorem active (w : List Bool) : Active (load w) := by
  refine ⟨ready w,?_⟩
  rw [enable,load,Watched.first_bit]

theorem script (w : List Bool) (t : Nat) :
    clocked.fires (run (code.row w) t) ↔ ∃ n, t=date (load w) n+1 := by
  rw [encoded,hits (active w)]

end Rule30.Quick.Pace
