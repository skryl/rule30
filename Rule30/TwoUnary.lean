import Rule30.TwoLiveTap
import Rule30.TwoCompare

/-!
The equality program and its strict-order variant, now run by raw
unary inputs. Both use the same row. The choice of detector selects
which exit of the check instruction accepts. The one-site observer
looks at −121 at the start of each test, with no lookahead.
-/
namespace Rule30.Two.Unary
open Double.Live
open Compare (PC)

/-- Only the exits of the last test depend on the chosen comparison. -/
def program (lt : Bool) (pc : PC) : Instr PC :=
  if lt && pc==.check then .decY .stop .growX else Compare.program pc

theorem equality_program : program false=Compare.program := by
  funext pc
  rfl

/-- A high first reading means X is zero. A high second reading
means Y is positive. Both readings are of the same physical site. -/
def follow (lt : Bool) (pc : PC) (v : Bool) : PC × Nat :=
  match pc with
  | .x => (if v then .check else .y,2)
  | .y => if v then (.x,62) else (.growY,57)
  | .check => (if v==lt then .stop else .growX,57)
  | .growX => (.growX,64)
  | .growY => (.growY,64)
  | .stop => (.stop,0)

def launch (w i j n : Nat) := run (encoder.row (input i j w)) (64*n)

theorem fresh (w i j n : Nat) (a : n≤i) (b : n≤j) :
    Fits (launch w i j n) (unary (i-n)) (unary (j-n)) := by
  have shift (k : Nat) (l : n≤k) : unary (k-n)=drop (unary k) n := by
    funext r
    simp only [unary,drop,show r≤k-n ↔ n+r≤k by omega]
  rw [launch,prepare,shift i a,shift j b]
  exact (fits_seed _ _ _).after n

/-- All rows below belong to one unmodified run. In each growth
state the other register is the actual excess after the last test. -/
inductive Rel (lt : Bool) (w : Nat) : Config PC → Row → Prop
  | x (i j n : Nat) (a : n≤i) (b : n≤j) :
      Rel lt w ⟨.x,i-n,j-n⟩ (launch w i j n)
  | y (i j n : Nat) (a : n<i) (b : n≤j) :
      Rel lt w ⟨.y,i-n-1,j-n⟩ (run (launch w i j n) 2)
  | check (i j : Nat) (b : i≤j) :
      Rel lt w ⟨.check,0,j-i⟩ (run (launch w i j i) 2)
  | growX (i j n : Nat) (b : i≤j) (g : decide (i<j)≠lt) :
      Rel lt w ⟨.growX,n,j-i-1⟩ (run (launch w i j i) (59+64*n))
  | growY (i j n : Nat) (a : j<i) :
      Rel lt w ⟨.growY,i-j-1,n⟩ (run (launch w i j j) (59+64*n))
  | stop (i j : Nat) (b : i≤j) (g : decide (i<j)=lt) :
      Rel lt w ⟨.stop,0,j-i-1⟩ (run (launch w i j i) 59)

variable {lt : Bool} {w : Nat} {s : Config PC} {x : Row}

theorem live (h : Rel lt w s x) :
    match program lt s.pc with
    | .decX _ _ => x (-121)=decide (s.x=0)
    | .decY _ _ => x (-121)=decide (0<s.y)
    | _ => True := by
  cases h with
  | x i j n a b =>
    have t := ((fresh w i j n a b).zero_tests _ _).1
    cases lt <;> exact t
  | y i j n a b =>
    have t := ((fresh w i j n (Nat.le_of_lt a) b).zero_tests _ _).2
    cases lt <;> exact t
  | check i j b =>
    have t := ((fresh w i j i (Nat.le_refl _) b).zero_tests _ _).2
    cases lt <;> exact t
  | _ => cases lt <;> trivial

theorem fires (lt : Bool) (w i j n t : Nat) :
    (detector lt).fires (run (launch w i j n) t) ↔
      64*n+t=64*i+59 ∧ i≤j ∧ decide (i<j)=lt := by
  rw [launch,← run_add]
  cases lt with
  | false => rw [coincidence,decide_eq_false_iff_not];omega
  | true => rw [before,decide_eq_true_eq];omega

theorem halt_signal (h : Rel lt w s x) (g : stopped (program lt) s) :
    (detector lt).fires x := by
  cases h with
  | stop i j b e => exact (fires ..).mpr ⟨rfl,b,e⟩
  | _ => cases lt <;> contradiction

/-- One control transition including its entire interval of silence. -/
def Next (lt : Bool) (w : Nat) (s : Config PC) (x : Row) (u : PC × Nat) :=
  u.1=(step (program lt) s).pc ∧ 0<u.2 ∧
  Rel lt w (step (program lt) s) (run x u.2) ∧
  ∀ t<u.2, ¬(detector lt).fires (run x t)

private theorem first (lt : Bool) (w i j n : Nat) (a : n≤i) (b : n≤j) :
    Next lt w ⟨.x,i-n,j-n⟩ (launch w i j n)
      (follow lt .x (launch w i j n (-121))) := by
  have read := ((fresh w i j n a b).zero_tests _ _).1
  have quiet (t : Nat) (l : t<2) :
      ¬(detector lt).fires (run (launch w i j n) t) := by rw [fires];omega
  rw [read]
  have e : program lt .x=.decX .y .check := by cases lt <;> rfl
  by_cases z : n=i
  · subst n
    rw [Nat.sub_self,Next,step,e]
    exact ⟨rfl,show 0<2 by decide,.check i j b,quiet⟩
  have p : i-n≠0 := by omega
  simp only [Next,step,e,if_neg p,decide_eq_false p]
  exact ⟨rfl,show 0<2 by decide,.y i j n (by omega) b,quiet⟩

private theorem next_test (lt : Bool) (w i j n : Nat) (a : n<i) (b : n≤j) :
    Next lt w ⟨.y,i-n-1,j-n⟩ (run (launch w i j n) 2)
      (follow lt .y (run (launch w i j n) 2 (-121))) := by
  have read := ((fresh w i j n (Nat.le_of_lt a) b).zero_tests _ _).2
  have quiet (len : Nat) (q : len≤62) (t : Nat) (l : t<len) :
      ¬(detector lt).fires (run (run (launch w i j n) 2) t) := by
    rw [← run_add,fires];omega
  have e : program lt .y=.decY .x .growY := by cases lt <;> rfl
  simp only [read,Next,step,e]
  by_cases z : n=j
  · subst n
    rw [Nat.sub_self,if_pos rfl,decide_eq_false (by decide : ¬0<0)]
    refine ⟨rfl,show 0<57 by decide,?_,quiet 57 (by decide)⟩
    rw [← run_add]
    exact .growY i j 0 a
  rw [if_neg (by omega : j-n≠0),decide_eq_true (by omega : 0<j-n)]
  refine ⟨rfl,show 0<62 by decide,?_,quiet 62 (by decide)⟩
  change Rel lt w ⟨.x,i-n-1,j-n-1⟩ (run (run (launch w i j n) 2) 62)
  rw [← run_add,launch,← run_add,show 64*n+(2+62)=64*(n+1) by omega,
    Nat.sub_sub,Nat.sub_sub]
  exact .x i j (n+1) a (by omega)

private theorem final_step (lt : Bool) (v : Nat) :
    step (program lt) ⟨.check,0,v⟩ =
      ⟨if decide (0<v)==lt then .stop else .growX,0,v-1⟩ := by
  cases v with
  | zero => cases lt <;> rfl
  | succ k =>
    rw [decide_eq_true (Nat.zero_lt_succ k)]
    cases lt <;> rfl

private theorem last_test (lt : Bool) (w i j : Nat) (b : i≤j) :
    Next lt w ⟨.check,0,j-i⟩ (run (launch w i j i) 2)
      (follow lt .check (run (launch w i j i) 2 (-121))) := by
  have read := ((fresh w i j i (Nat.le_refl i) b).zero_tests _ _).2
  have flag : decide (0<j-i)=decide (i<j) := by
    by_cases h : i<j
    · rw [decide_eq_true h,decide_eq_true (by omega)]
    rw [decide_eq_false h,decide_eq_false (by omega)]
  rw [read,Next,final_step,flag]
  refine ⟨rfl,show 0<57 by decide,?_,?_⟩
  · change Rel lt w ⟨if decide (i<j)==lt then .stop else .growX,0,j-i-1⟩
      (run (run (launch w i j i) 2) 57)
    rw [← run_add]
    simp only [beq_iff_eq]
    split
    · exact .stop i j b ‹_›
    exact .growX i j 0 b ‹_›
  intro t h
  change t<57 at h
  rw [← run_add,fires];omega

theorem instruction (h : Rel lt w s x) (a : ¬stopped (program lt) s) :
    Next lt w s x (follow lt s.pc (x (-121))) := by
  cases h with
  | x i j n e f => exact first lt w i j n e f
  | y i j n e f => exact next_test lt w i j n e f
  | check i j b => exact last_test lt w i j b
  | growX i j n b g =>
    have p : program lt .growX=.incX .growX := by cases lt <;> rfl
    simp only [Next,step,p,follow]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add,show 59+64*n+64=59+64*(n+1) by omega]
      exact .growX i j (n+1) b g
    intro t _
    rw [← run_add,fires]
    exact fun k => g k.2.2
  | growY i j n b =>
    have p : program lt .growY=.incY .growY := by cases lt <;> rfl
    simp only [Next,step,p,follow]
    refine ⟨trivial,by decide,?_,?_⟩
    · rw [← run_add,show 59+64*n+64=59+64*(n+1) by omega]
      exact .growY i j (n+1) b
    intro t _
    rw [← run_add,fires];omega
  | stop i j b g => cases lt <;> exact False.elim (a rfl)

/-- The right-hand payload is unconstrained. The same two periodic
backgrounds work for both tests, all input pairs and all payloads. -/
def simulation (lt : Bool) (w : Nat) : Realizes (program lt) (detector lt) where
  Rel := Rel lt w
  finish := by
    intro s x h g
    exact ⟨0,halt_signal h g⟩
  advance := by
    intro s x h g
    obtain ⟨_,p,r,q⟩ := instruction h g
    exact ⟨_,p,r,q⟩

theorem valid (lt : Bool) (i j w : Nat) :
    (simulation lt w).Rel ⟨.x,i,j⟩ (encoder.row (input i j w)) :=
  Rel.x i j 0 (Nat.zero_le _) (Nat.zero_le _)

theorem alarm (lt : Bool) (i j w : Nat) :
    Halts (step (program lt)) (stopped (program lt)) ⟨.x,i,j⟩ ↔
      (detector lt).eventually (encoder.row (input i j w)) :=
  (simulation lt w).correct (valid lt i j w)

theorem equal (i j w : Nat) :
    Halts (step Compare.program) (stopped Compare.program) ⟨.x,i,j⟩ ↔
      (detector false).eventually (encoder.row (input i j w)) := by
  rw [← equality_program,alarm false i j w]

theorem strict (i j : Nat) :
    Halts (step (program true)) (stopped (program true)) ⟨.x,i,j⟩ ↔ i<j := by
  rw [alarm true i j 0]
  simp [Detector.eventually,before]

end Rule30.Two.Unary
