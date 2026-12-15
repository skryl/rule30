import Rule30.QuickStopLoopbackContact

/-! Literal tape readout, write gate and exact cyclic tag step. -/
namespace Rule30.Quick.Stop.Free.Port.Loopback

-- The live states have only present-time tests. The done state witnesses
-- a miss at the smaller gate followed by a guaranteed hit one beat later.
inductive Rel : Cfg → Row → Prop where
  | done {x : Row} (s : Bool) : Done x → Rel (config s []) x
  | last {x : Row} {s v : Bool} : (s=false ∨ v=false) → Last x v → Rel (config s [v]) x
  | pair {x : Row} {a b : Bool} : Pair x a b → Rel (config false [a,b]) x
  | write {x : Row} : Write x → Rel (config true [true]) x
  | both {x : Row} : Both x → Rel (config false [true,true]) x
  | fewer {x : Row} : Both x → Rel (config false [true,false]) (switch x)

variable {x : Row} {c : Cfg} {w : List Bool} {k t : Nat}

theorem Rel.wait (h : Rel c x) : Armed x ∧ hit x=false := by
  suffices Done x ∨ Primed x by
    rcases this with a | a
    · exact ⟨a.1,a.2.2.2 0 (by decide)⟩
    exact ⟨a.armed,a.wait⟩
  cases h with
  | done _ p => exact .inl p
  | last _ p => exact .inr p.1
  | pair p => exact .inr p.1
  | write p => exact .inr p.1.primed
  | both p => exact .inr p.1.primed
  | fewer p => exact .inr p.different.1

theorem Rel.read (h : Rel c x) : tape x=c.tape := by
  cases h with
  | done _ p => exact p.read
  | last _ p => exact p.read
  | pair p => exact p.read.1
  | write p => exact p.read.1
  | both p => exact p.read.1
  | fewer p => exact p.fewer.1

theorem Rel.stopped (h : Rel c x) (d : CTS.halted c) : Done x := by
  cases h with
  | done _ p => exact p
  | _ => cases d

theorem Rel.appended (h : Rel c x) (d : ¬CTS.halted c) :
    append x=(decide (c.phase.val=1) && x 22) := by
  cases h with
  | done _ _ => exact False.elim (d rfl)
  | last e p =>
    rcases e with e|e
    · rw [p.2.2.2.1,e]
      rfl
    rw [p.2.2.2.1,p.2.2.1,e,Bool.and_false]
  | pair p => exact p.read.2
  | write p =>
    rw [p.read.2,(bits x).2.1,p.2]
    rfl
  | both p => exact p.read.2
  | fewer p => exact p.fewer.2

theorem Rel.step (h : Rel c x) (d : ¬CTS.halted c) :
    Rel (CTS.next c) (run x 11) := by
  cases h with
  | done _ _ => exact False.elim (d rfl)
  | @last _ s v e p =>
    have a : CTS.next (config s [v])=config (!s) [] := by
      cases s <;> cases v <;> try rfl
      rcases e with e|e <;> contradiction
    rw [a]
    exact .done _ p.pop
  | @pair _ a b p =>
    have a' : CTS.next (config false [a,b])=config true [b] := by cases a <;> rfl
    rw [a']
    cases b
    · exact .last (.inr rfl) p.remove
    exact .write p.keep
  | write p => exact .both p.fill
  | both p => exact .write p.pop
  | fewer p => exact Rel.last (s:=true) (.inr rfl) p.delete

theorem Rel.update (h : Rel c x) (d : ¬CTS.halted c) :
    tape (run x 11)=(tape x).tail ++ if append x then [true,true] else [] := by
  rw [(h.step d).read,h.read]
  cases h with
  | done _ _ => exact False.elim (d rfl)
  | @last _ s v e p =>
    rw [p.2.2.2.1]
    cases s <;> cases v <;> try rfl
    rcases e with e|e <;> contradiction
  | @pair _ a b p => rw [p.read.2];cases a <;> rfl
  | write p => rw [p.read.2];rfl
  | both p => rw [p.read.2];rfl
  | fewer p => rw [p.fewer.2];rfl

theorem start (d : w.length≤2) : Rel (CTS.initial program w) (row w) := by
  match w with
  | [] => exact .done false startEmpty
  | [a] => exact .last (.inl rfl) (startOne a)
  | [a,b] => exact .pair (startTwo a b)
  | _::_::_::_ => simp at d

end Rule30.Quick.Stop.Free.Port.Loopback
