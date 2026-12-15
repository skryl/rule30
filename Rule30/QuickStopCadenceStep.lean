import Rule30.QuickStopCadenceLoop

/-! An inductive certificate for the finite transient and both
infinite terminal regimes. The parameter bounds only the transient.
No upper bound is imposed on the number of recurring contacts. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word)

inductive Rel : Nat → Cfg → Row → Prop where
  | done {n c x} : CTS.halted c → Primed x → delay x=2 → Rel n c x
  | action {n c x} : ¬CTS.halted c → Primed x →
      delay x=0 → delay (run x 11)=0 → head (port c x)=c.tape.headD false →
      Rel n (CTS.next c) (run x 22) → Rel (n+1) c x
  | loop {n x b} (p : Bool) : Loop x b → Rel n (cyclicState p b) x

variable {x : Row} {c : Cfg} {n : Nat}

theorem Rel.warm (r : Rel n c x) : Primed x := by
  cases r with
  | done _ v _ | action _ v _ _ _ _ => exact v
  | loop _ v => exact v.1.primed

theorem Rel.extend (r : Rel n c x) : Rel (n+1) c x := by
  induction r with
  | done h v e => exact .done h v e
  | action d v e f g _ ih => exact .action d v e f g ih
  | loop p v => exact .loop p v

theorem Rel.drop (r : Rel (n+1) c x) (d : ¬CTS.halted c) :
    Rel n (CTS.next c) (run x 22) := by
  cases r with
  | done h => contradiction
  | action _ _ _ _ _ g => exact g
  | loop p v =>
    rw [(transition p _).1]
    exact .loop _ v.back

theorem Rel.step (r : Rel n c x) (d : ¬CTS.halted c) :
    Rel n (CTS.next c) (run x 22) := r.extend.drop d

theorem Rel.held (r : Rel n c x) (d : ¬CTS.halted c) :
    head (port c x)=c.tape.headD false ∧
    delay x=0 ∧ delay (run x 11)=0 := by
  cases r with
  | done h => contradiction
  | action _ _ e f g _ => exact ⟨g,e,f⟩
  | loop p v =>
    refine ⟨(v.read p).1.trans (transition p _).2.1.symm,?_,?_⟩
    · rw [delay,v.2]
      split <;> decide
    rw [delay,v.1.toggle.2,v.2]
    split <;> decide

theorem Rel.write (r : Rel n c x) (d : ¬CTS.halted c) :
    append (port c x)=Triplet.writing c :=
  enabled r.warm (r.held d).1

theorem Rel.empty (r : Rel n c x) :
    Cadence.empty (port c x)=true ↔ CTS.halted c := by
  rw [test r.warm]
  by_cases d : CTS.halted c
  · have e : delay x=2 := by
      cases r with
      | done _ _ q => exact q
      | action h => contradiction
      | loop p v => exact False.elim ((transition p _).2.2.2 d)
    have f : First (issued x) 0 := ⟨by rw [issued,choice,show run x (11*0)=x by rfl,e];decide,
      fun _ l => by omega⟩
    have u := r.warm.first f
    rw [show choice x 0=2 from e] at u
    exact iff_of_true (r.warm.armed.loss u).1 d
  have m := (r.held d).2
  have q := r.warm.reset m.1
  have g := q.reset m.2
  have h (k : Nat) (l : k<3) : trial x k=false := by
    rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
    · exact r.warm.wait
    · exact q.wait
    rw [trial,show 11*2=11+11 by decide,run_add]
    exact g.wait
  rw [r.warm.armed.through h (by decide)]
  exact iff_of_false (by decide) d

end Rule30.Quick.Stop.Free.Port.Cadence
