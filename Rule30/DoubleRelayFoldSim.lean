import Rule30.DoubleRelayFoldTape

/-!
Instruction simulation. Every active instruction, including each
conditional zero exit, takes exactly thirteen ticks. At the last
judge the actual terminal bit selects halt or permanent silence.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape At flow)
open Window (alarm)

variable {m i : Nat} {x : Row} {q : Bool} {ds rs : Tape} {k : Part} {s : State}

theorem joined (ds rs : Tape) (q : Bool) :
    flow (ds++rs) q=flow rs (flow ds q) := by
  induction ds generalizing q with
  | nil => rfl
  | cons d ds ih => rw [List.cons_append,flow,flow,ih]

theorem consume (h : At m x (ds++rs) q) :
    At m (run x (13*ds.length)) rs (flow ds q) := by
  induction ds generalizing q x with
  | nil => exact h
  | cons d ds ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,flow]
    exact ih h.next

def stage (k : Part) (q : Bool) (i : Nat) (m : Nat) (x : Row) :=
  At m x (k.block.drop i++k.rest) (flow (k.block.take i) q)

theorem enter (h : At m x k.tape q) : stage k q 0 m x := by
  rw [k.split] at h;exact h

theorem last (h : stage k q k.steps m x) : At m x k.rest (k.out q) := by
  rwa [stage,←k.length,List.drop_length,List.nil_append,List.take_length,k.change] at h

theorem next (h : stage k q i m x) (l : i<k.steps) :
    stage k q (i+1) m (run x 13) ∧ ∀ j<13,¬alarm.fires (run x j) := by
  have e : i<k.block.length := by rwa [k.length]
  unfold stage at *
  rw [List.drop_eq_getElem_cons e,List.cons_append] at h
  rw [List.take_add_one,List.getElem?_eq_getElem e,Option.toList_some,joined,flow,flow]
  exact ⟨h.next,fun j hj => h.wait _ (by rw [List.length_cons];omega)⟩

inductive Live (m : Nat) : State → Row → Prop
  | active {k q i x} (l : i<k.steps) (h : stage k q i m x) : Live m (k.during q i) x
  | settled {x q} (h : At m x [] q) : Live m (final q) x
  | silent {x j} (h : Wire.East x j) (l : Wire.right m 0<j)
      (off : ¬alarm.eventually x) : Live m (final false) x

theorem start (h : At m x k.tape q) : Live m (k.start q) x :=
  .active k.nonempty (enter h)

theorem out (h : stage k q k.steps m x) : Live m (k.next q) x := by
  have g := last h
  rw [Part.next]
  rw [Part.rest] at g
  cases e : k.resume with
  | some j =>
    rw [e] at g
    exact start (k:=j) g
  | none =>
    rw [e] at g
    exact .settled g

theorem Live.finish (h : Live m s x) (e : stopped table s) :
    alarm.eventually x := by
  cases h with
  | active l _ => exact False.elim (Part.running _ _ l e)
  | @settled x q h =>
    cases q with
    | true => exact h.report.ever.mpr rfl
    | false => cases e
  | silent _ _ _ => cases e

theorem Live.advance (h : Live m s x) (e : ¬stopped table s) :
    Live m (step table s) (run x 13) ∧ ∀ j<13, ¬alarm.fires (run x j) := by
  cases h with
  | @active k q i x l h =>
    obtain ⟨u,b⟩ := Fold.next h l
    rw [Part.one]
    refine ⟨?_,b⟩
    by_cases r : i+1=k.steps
    · rw [r] at u;rw [r,k.complete];exact Fold.out u
    exact .active (by omega) u
  | @settled x q h =>
    cases q with
    | true => exact False.elim (e rfl)
    | false =>
      have off : ¬alarm.eventually x := by rw [h.report.ever];decide
      refine ⟨.silent (h.east.run 13) (by rw [List.length_nil];omega) ?_,
        fun j _ b => off ⟨j,b⟩⟩
      rintro ⟨t,v⟩
      exact off ⟨13+t,by rw [run_add];exact v⟩
  | silent u l off =>
    refine ⟨.silent (u.run 13) (by omega) ?_,fun j _ b => off ⟨j,b⟩⟩
    rintro ⟨t,v⟩
    exact off ⟨13+t,by rw [run_add];exact v⟩

def sim : Realizes table alarm where
  Rel s x := ∃ m, Live m s x
  finish := by rintro s x ⟨m,h⟩ e;exact h.finish e
  advance := by
    rintro s x ⟨m,h⟩ e
    exact ⟨13,by decide,⟨m,(h.advance e).1⟩,(h.advance e).2⟩

end Rule30.Two.Feedback.Five.Watch.Fold
