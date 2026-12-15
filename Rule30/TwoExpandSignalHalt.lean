import Rule30.TwoExpandSignalInstall

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

open Key (Program)
variable {m : Nat}

def ending (p : Program m) (q : Fin m) :=
  route (decide (p (label q true (p q))=.halt)) (decide (p (label q false (p q))=.halt))

theorem chosen_label (p : Program m) (c : Key.State m) (k : Nat) :
    label c.pc (Key.short (magnitude c k) (p c.pc)) (p c.pc)=(Two.step p c).pc := by
  rw [←exit p c k]
  cases p c.pc <;> rfl

theorem verdict (p : Program m) (c : Key.State m) (k : Nat) :
    (ending p c.pc).value (result (Key.code p c k) true)=
      decide (p (Two.step p c).pc=.halt) := by
  rw [ending,truth,Key.code,Key.choice _ _ (show 0<magnitude c k from positive _ _ _),
    ←chosen_label p c k]
  cases Key.short (magnitude c k) (p c.pc) <;> rfl

def deadline (p : Program m) (c : Key.State m) (k : Nat) :=
  time (ending p c.pc) (Key.code p c k)

def encoder (p : Program (m+1)) :=
  install (fun w => ending p (Key.parse m w).1.pc)
    (fun w => Key.code p (Key.parse m w).1 (Key.parse m w).2)

theorem both (p : Program (m+1)) (c : Key.State (m+1)) (k t : Nat) :
    let z := run ((encoder p).row (Key.input c k)) t
    (alarm.fires z ↔ t=Key.date (Two.step p c) (k+spent p c)) ∧
    (bell.fires z ↔ deadline p c k≤t ∧ (t-deadline p c k)%17=0 ∧ stopped p (Two.step p c)) := by
  dsimp only
  rw [encoder,physical,Key.parse_ok]
  have a := broadcast (ending p c.pc) (Key.code p c k) (loaded _) t
  rw [Key.stamp,verdict,Rings,decide_eq_true_eq] at a
  exact a

theorem accepts (p : Program (m+1)) (c : Key.State (m+1)) (k : Nat) :
    bell.eventually ((encoder p).row (Key.input c k)) ↔ stopped p (Two.step p c) := by
  constructor
  · rintro ⟨t,h⟩
    exact ((both p c k t).2.mp h).2.2
  intro h
  exact ⟨deadline p c k,(both p c k _).2.mpr ⟨Nat.le_refl _,by simp,h⟩⟩

theorem order (p : Program m) (c : Key.State m) (k : Nat) :
    Key.date (Two.step p c) (k+spent p c)<deadline p c k := by
  have v := boundary _ _ ((Key.stamp p c k _).mpr rfl)
  unfold deadline time
  omega

end Stop

end Rule30.Two.Expand.Signal
