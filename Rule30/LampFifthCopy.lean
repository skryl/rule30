import Rule30.LampFifthEvery

/-!
Connect a late change during a round to the actual wall, gate and
register. In particular an unsafe comparison cannot satisfy the
physical high gate at tick seven.
-/
namespace Rule30.Quick.LampFifth

open LampLag (Quiet)
open LampLoop (alter)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def High (u : Row) := u 1=true ∧ u 2=true

/-- The comparison starts on tick t of the first round. -/
def First (v : Row) (t : Nat) :=
  (gate true).fires (run v (7-t)) ∧ High (run v (8-t))

/-- The first two writes remain high and the third alarm is absent. -/
def Through (v : Row) (t : Nat) :=
  First v t ∧ High (run v (16-t)) ∧ ¬alarm.fires (run v (23-t))

/-- One more round of delay. Keep the first gate and its two
copies high, then require silence for the next three rounds. -/
def Longer (v : Row) (t : Nat) := First v t ∧ Quiet (run v (8-t))

def late (x j t : Nat) :=
  let y := after x j t
  !(before x j t).testBit 0 && LampLag.high y && LampLag.success y

def copy (u : Row) (i : Int) (t : Nat) := alter i (run u t)

variable {x t : Nat}

theorem High.row : High (Quick.row x) ↔ LampLag.high x=true := by
  rw [LampLag.high,Bool.and_eq_true];rfl

theorem altered (x j t : Nat) :
    alter (1+↑j) (state t x)=state t (x ^^^ 2^j) := by
  funext i
  by_cases l : i≤0
  · rw [alter,if_neg (by omega),left _ _ l,left _ _ l]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=1+↑k := ⟨(i-1).toNat,by omega⟩
  rw [alter,right,right,right,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : j=k
  · subst j;simp
  rw [if_neg (by omega),decide_eq_false h,Bool.xor_false]

theorem advance (x t d : Nat) (l : t+d≤7) :
    run (state t x) d=state (t+d) (sweep x d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih (by omega),one,sweep,show clock (t+d)=clock d by
      unfold clock;rw [decide_eq_true (by omega),decide_eq_true (by omega)]]
    · rfl
    omega

theorem atSeven (h : Ready x) (j : Nat) (l : t≤7) :
    run (copy (row x) (1+↑j) t) (7-t)=state 7 (before x j t) := by
  rw [copy,h.partial t (by omega),altered,advance _ _ _ (by omega),
    show t+(7-t)=7 by omega];rfl

theorem pass (h : Ready x) (j : Nat) (l : t≤7) (q : (before x j t).testBit 0=false) :
    run (copy (row x) (1+↑j) t) (8-t)=row (after x j t) := by
  rw [show 8-t=7-t+1 by omega,run,atSeven h j l,one _ _ (fun _ => q)]
  rfl

theorem first_iff (h : Ready x) (j : Nat) (l : t≤7) :
    First (copy (row x) (1+↑j) t) t ↔
      (before x j t).testBit 0=false ∧ LampLag.high (after x j t)=true := by
  rw [First,atSeven h j l,gate_iff,edge]
  constructor
  · rintro ⟨⟨_,a,_⟩,b⟩
    rw [pass h j l a,High.row] at b
    exact ⟨a,b⟩
  rintro ⟨a,b⟩
  rw [pass h j l a,High.row]
  have e : (after x j t).testBit 0=true := (LampLag.active b).2
  rw [after,Watched.tick_zero,localRule,a] at e
  simp at e
  exact ⟨⟨rfl,a,e⟩,b⟩

theorem success_iff (h : Ready x) (j : Nat) (l : t≤7) :
    success x j t=true ↔ Through (copy (row x) (1+↑j) t) t := by
  simp only [success,Bool.and_eq_true,Bool.not_eq_true',Through,first_iff h j l]
  rw [and_assoc (a:=_ ∧ _)]
  refine and_congr_right fun a => ?_
  have p := (LampLag.active a.2).1
  rw [show 16-t=8-t+8 by omega,show 23-t=8-t+8+7 by omega,run_add _ (8-t+8) 7,
    run_add _ (8-t) 8,pass h j l a.1,p.pass,High.row,p.next.readout]
  change _ ↔ _ ∧ ¬(7%8=7 ∧ mark (Quick.next (after x j t))=true)
  simp

theorem late_iff (h : Ready x) (j : Nat) (l : t≤7) :
    late x j t=true ↔ Longer (copy (row x) (1+↑j) t) t := by
  simp only [late,Bool.and_eq_true,Bool.not_eq_true',Longer,first_iff h j l]
  refine and_congr_right fun a => ?_
  have e : (after x j t).testBit 0=true := (LampLag.active a.2).2
  have o : LampLag.Open (after x j t) := by rw [LampLag.Open,e];rfl
  rw [pass h j l a.1,o.silent]

theorem works_iff (h : Ready x) (j : Nat) (l : t≤7) :
    works x j t=true ↔
      run (row x) t (1+↑j) ≠ run (row x) (t-1) (1+↑j) ∧
      Through (copy (row x) (1+↑j) t) t := by
  rw [works,Bool.and_eq_true,success_iff h j l]
  refine and_congr_left' ?_
  rw [h.partial t (by omega),h.partial (t-1) (by omega),right,right,changed]
  cases (sweep x t).testBit j <;> cases (sweep x (t-1)).testBit j <;> decide

end Rule30.Quick.LampFifth
