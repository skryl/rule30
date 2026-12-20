import Rule30.BobbinLogicReturnChecks

/-! One finite controller table would remove the instruction budget.
The theorem below is conditional. It supplies no table with a cycle. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Cycle
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {Q : Type} {p : Q → Two.Instr Q} {f : Store Q}

theorem changes {s t u v : Tape} (g : Drift.Sends s u t v) (e : s≠t) : u≠[] := by
  intro h
  apply e
  rw [←g.1,h,Action.none]

theorem nonempty (h : Valid p f) (s : Two.Config Q) : (encode f s).ones≠[] := by
  have a := h s.pc
  have g : (f s.pc).front≠[] ∨ (f s.pc).center≠[] := by
    cases z : p s.pc with
    | incX r =>
      rw [z,ok,accepts] at a
      exact .inl (changes a.1 (by decide))
    | incY r =>
      rw [z,ok,accepts] at a
      exact .inr (changes a.2.1 (by decide))
    | decX n r =>
      rw [z,ok,Bool.and_eq_true,accepts] at a
      exact .inl (changes a.1.1 (by decide))
    | decY n r =>
      rw [z,ok,Bool.and_eq_true,accepts] at a
      exact .inl (changes a.1.1 (by decide))
    | halt =>
      rw [z,ok,accepts] at a
      exact .inl (changes a.1 (by decide))
  intro e
  simp only [encode,run,body,List.append_eq_nil_iff] at e
  exact g.elim (fun f => f e.1.1.1.1) (fun f => f e.1.1.2)

theorem live (h : Valid p f) (s : Two.Config Q) (g : ¬Two.stopped p s) :
    turns (encode f s) 50=encode f (Two.step p s) := by
  rw [advance h]
  unfold Two.stopped at g
  cases e : p s.pc <;> first | rfl | contradiction

theorem infinite (h : Valid p f) (s : Two.Config Q)
    (g : ¬Halts (Two.step p) (Two.stopped p) s) (j : Nat) :
    turns (encode f s) (50*j)=encode f (iterateSource (Two.step p) s j) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    have e : ¬Two.stopped p s := fun a => g ⟨0,a⟩
    have t : ¬Halts (Two.step p) (Two.stopped p) (Two.step p s) := by
      rintro ⟨k,z⟩
      exact g ⟨k+1,z⟩
    rw [show 50*(j+1)=50+50*j by omega,turns.add,live h s e,ih _ t,iterateSource]

theorem drains_iff (h : Valid p f) (s : Two.Config Q) :
    drains (encode f s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨t,e⟩
    apply Classical.byContradiction
    intro g
    have quiet (k : Nat) : (turns (encode f s) (t+k)).ones=[] := by
      induction k with
      | zero => exact e
      | succ k ih => rw [Nat.add_succ,turns,turn,ih];rfl
    have a := quiet (49*t)
    rw [show t+49*t=50*t by omega,infinite h s g t] at a
    exact nonempty h _ a
  rintro ⟨k,e⟩
  induction k generalizing s with
  | zero =>
    change p s.pc=.halt at e
    exact ⟨50,by rw [advance h,e]⟩
  | succ k ih =>
    by_cases g : Two.stopped p s
    · unfold Two.stopped at g
      exact ⟨50,by rw [advance h,g]⟩
    rw [Depth.drop _ 50,live h s g]
    exact ih _ e

def install (f : Store Q) (s : Two.Config Q) : Word := Energy.literal 0 (encode f s).ones

theorem source_iff (h : Valid p f) (s : Two.Config Q) :
    (∃t,line source (install f s) t=[]) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [Fifo.halt,install,Energy.install]
  exact drains_iff h s

theorem cm2 (r : Two.CM.Table) {w : Store (Two.CM.Label r)}
    (h : Valid (Two.CM.program r) w) (s : Two.CM.State) :
    (∃t,line source (install w (Two.CM.start r s)) t=[]) ↔ Two.CM.Terminates r s :=
  (source_iff h _).trans ((Two.CM.correct r s).trans (Two.CM.partialRun r s))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Cycle
