import Rule30.DualEncoding

/-!
The default instruction keeps using both stored values at every
stage. At any selected stage one can choose the phase with both bits
set. Clearing either one changes the NAND output at the next stage.
The original and the two alternatives stay pairwise distinct forever.
-/
namespace Rule30.Twin.Dual
open RingScan

theorem alive (s : Pair) : feedback s≠zero := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem cycle (s : Pair) (a : s≠zero) : feedback (feedback (feedback s))=s := by
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> first | rfl | exact False.elim (a rfl)

theorem eval_alive (s : Pair) (a : s≠zero) (n : Nat) : eval blankProgram s n≠zero := by
  cases n with
  | zero => exact a
  | succ n => exact alive _

theorem distinct (s t : Pair) (a : s≠zero) (b : t≠zero) (c : s≠t) (n : Nat) :
    eval blankProgram s n≠eval blankProgram t n := by
  induction n with
  | zero => exact c
  | succ n ih =>
    intro e
    have u : feedback (eval blankProgram s n)=feedback (eval blankProgram t n) := e
    apply ih
    rw [← cycle _ (eval_alive _ a n),← cycle _ (eval_alive _ b n),u]

theorem phase (k : Nat) (v : Pair) (a : v≠zero) :
    ∃ s,s≠zero ∧ eval blankProgram s k=v := by
  induction k generalizing v with
  | zero => exact ⟨v,a,rfl⟩
  | succ k ih =>
    obtain ⟨u,b,h⟩ := ih (feedback (feedback v)) (alive _)
    exact ⟨u,b,by rw [eval,h];exact cycle _ a⟩

theorem both_inputs (s : Pair) (h k : Nat) (a : eval blankProgram s k=both) :
    let v := view blankProgram s h k
    let read (t : Pair) := ports (test blankProgram s h k t 1) (address (k+1))
    ports v (address k)=both ∧
    set v (address k) high=replace v (address k+12) false ∧
    set v (address k) low=replace v (address k+32) false ∧
    read high=both ∧ read low=high ∧
    ports (view blankProgram s h (k+1)) (address (k+1))=low := by
  dsimp only
  have b := first_only blankProgram s h k false
  have c := second_only blankProgram s h k false
  rw [a] at b c
  rw [value,value,eval,a,response,response]
  exact ⟨rfl,b,c,rfl,rfl,rfl⟩

def rerouted (s : Pair) (h k : Nat) (t : Pair) (n : Nat) :=
  ports (atTime (seedAt blankProgram s k t) (tick h (k+n))) (address (k+n))

theorem rerouted_value (s : Pair) (h k : Nat) (t : Pair) (n : Nat) :
    rerouted s h k t n=eval blankProgram t n := (future _ _ _ _ _ _).1

theorem forever (s : Pair) (h k n : Nat) :
    let r (t : Pair) := rerouted s h k t n
    r high≠r low ∧ r high≠r both ∧ r low≠r both := by
  dsimp only
  rw [rerouted_value,rerouted_value,rerouted_value]
  exact ⟨distinct _ _ (by decide) (by decide) (by decide) _,
    distinct _ _ (by decide) (by decide) (by decide) _,
    distinct _ _ (by decide) (by decide) (by decide) _⟩

theorem unchanged (s : Pair) (k : Nat) (a : eval blankProgram s k=both) :
    seedAt blankProgram s k both=input blankProgram s := by
  have e := (invariant blankProgram s k).read
  rw [a] at e
  have d : set (stage blankProgram s k) (address k) both=stage blankProgram s k := by
    funext j
    rw [set]
    split
    · subst j;exact congrArg Pair.a e.symm
    split
    · subst j;exact congrArg Pair.b e.symm
    rfl
  rw [seedAt,d,stage,cancel]

theorem loop_after (w : List Update) (s : Pair) (k : Nat) (a : w.length≤k) :
    eval (jobs w) s (k+4)=eval (jobs w) s (k+1) := by
  rw [eval,eval,eval,after_list w _ (by omega),after_list w _ (by omega),
    after_list w _ (by omega)]
  apply cycle
  rw [eval,after_list w k a]
  exact alive _

end Rule30.Twin.Dual
