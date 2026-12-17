import Rule30.BobbinLogicRadixRate

/-! If the halting language in the multiplicity n has no eventual
period which is a power of five, successive fresh quotient readings
must be possible to every depth on a nested family of inputs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Energy (mass threes)
set_option Elab.async false

def Periodic (x : Register) (k : Nat) :=
  ∀n,5^k≤n → (drains (input x n) ↔ drains (input x (n+5^k)))

def FiniteTest (x : Register) := ∃k,Periodic x k

variable {x : Register} {k m t : Nat}

theorem Periodic.repeatAt (h : Periodic x k) (n i : Nat) (a : 5^k≤n) :
    drains (input x n) ↔ drains (input x (n+5^k*i)) := by
  induction i with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (h _ (by omega))

theorem Periodic.later (h : Periodic x k) (a : k≤m) : Periodic x m := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
  intro n l
  have b := Nat.pow_le_pow_right (by decide : 0<5) (Nat.le_add_right k i)
  rw [Nat.pow_add]
  exact h.repeatAt _ _ (Nat.le_trans b l)

theorem Fires.verdict (a : Fires x t) (n : Nat) (d : Digit) :
    drains (input x (5*n+d.val)) ↔ drains (input (branch (orbit x t) d) n) := by
  rw [Depth.drop _ (t+1),a.transition]

theorem assemble (a : Fires x t) (h : ∀d,Periodic (branch (orbit x t) d) k) :
    Periodic x (k+1) := by
  intro n l
  let d := phase n
  have p : 5*(n/5)+d.val=n := (Nat.add_comm ..).trans (Nat.mod_add_div n 5)
  rw [Nat.pow_succ'] at l ⊢
  have g := (a.verdict (n/5) d).trans
    ((h d _ (by omega)).trans (a.verdict (n/5+5^k) d).symm)
  rw [p,Nat.mul_add,show 5*(n/5)+5*5^k+d.val=n+5*5^k by omega] at g
  exact g

theorem together (a : Fires x t) (h : ∀d,FiniteTest (branch (orbit x t) d)) : FiniteTest x := by
  obtain ⟨i,u⟩ := h 0
  obtain ⟨j,v⟩ := h 1
  obtain ⟨k,w⟩ := h 2
  obtain ⟨l,y⟩ := h 3
  obtain ⟨m,z⟩ := h 4
  refine ⟨i+j+k+l+m+1,assemble a ?_⟩
  intro d
  have r : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by decide +revert
  rcases r with rfl|rfl|rfl|rfl|rfl
  · exact u.later (by omega)
  · exact v.later (by omega)
  · exact w.later (by omega)
  · exact y.later (by omega)
  · exact z.later (by omega)

theorem continueReading (h : ¬FiniteTest x) :
    ∃t d,Fires x t ∧ ¬FiniteTest (branch (orbit x t) d) := by
  rcases dichotomy x with p|⟨t,a⟩
  · exact (h ⟨0,fun n l => Before.verdict p n (n+5^0) l (by omega)⟩).elim
  apply Classical.byContradiction
  intro b
  exact h (together a (fun d => Classical.byContradiction (fun e => b ⟨t,d,a,e⟩)))

theorem unbounded (h : ¬FiniteTest x) (k : Nat) :
    ∃s : Tape,∃t y,s.length=k ∧ Trace x s t y ∧ ¬FiniteTest y := by
  induction k generalizing x with
  | zero => exact ⟨[],0,x,rfl,Trace.done _,h⟩
  | succ k ih =>
    obtain ⟨u,d,f,g⟩ := continueReading h
    obtain ⟨s,t,y,p,a,e⟩ := ih g
    exact ⟨d::s,u+1+t,y,by rw [List.length_cons,p],Trace.more _ f a,e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
