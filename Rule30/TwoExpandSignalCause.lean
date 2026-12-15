import Rule30.TwoExpandSignalFork

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

open Key (Program)
variable {m : Nat}

def alternate (p : Program m) (c : Key.State m) (k : Nat) :=
  177*179*otherSlot c.pc (magnitude c k) (p c.pc)

theorem other_truth (p : Program m) (c : Key.State m) (k : Nat) :
    (ending p c.pc).value (!Key.short (magnitude c k) (p c.pc))=
      decide (p (other p c k)=.halt) := by
  rw [ending,truth,other]
  cases Key.short (magnitude c k) (p c.pc) <;> rfl

theorem shifted (p : Program m) (c : Key.State m) (k : Nat) :
    alternate p c k≠Key.date (Two.step p c) (k+spent p c) := by
  rw [alternate,←Key.encoded p c k]
  have d := displaced c.pc (magnitude c k) (p c.pc) (positive _ _ _)
  omega

theorem inside_dates (p : Program m) (c : Key.State m) (k j : Nat)
    (h : j<177*179*Key.firstSlot (magnitude c k) (p c.pc)) :
    j<Key.date (Two.step p c) (k+spent p c) ∧
    j<alternate p c k ∧ alternate p c k<deadline p c k := by
  have l : 0<magnitude c k := positive _ _ _
  have a := Key.room c.pc (p c.pc) l
  rw [←Key.encoded p c k,alternate,deadline,time,Key.code,Key.size _ _ l]
  unfold otherSlot Key.slot
  split <;> omega

def intervene (x : Row) (j t : Nat) :=
  if t<j then run x t else run (change (run x j)) (t-j)

theorem coupling (p : Program (m+1)) (c : Key.State (m+1)) (k : Nat) :
    let x := (encoder p).row (Key.input c k)
    ∃ j, (j+177=177*179*Key.firstSlot (magnitude c k) (p c.pc) ∨
          j+354=177*179*Key.firstSlot (magnitude c k) (p c.pc)) ∧
      run x j (-3)=true ∧
      ∀ t, (alarm.fires (intervene x j t) ↔ t=alternate p c k) ∧
           (bell.fires (intervene x j t) ↔ deadline p c k≤t ∧
              (t-deadline p c k)%17=0 ∧ p (other p c k)=.halt) := by
  dsimp only
  have ready : Live ((encoder p).row (Key.input c k)) 0 true
      (chain (ending p c.pc) (Key.code p c k)) := by
    rw [encoder,physical,Key.parse_ok]
    exact loaded _
  obtain ⟨j,d,u,v⟩ := fork (ending p c.pc) c.pc (p c.pc)
    (show 0<magnitude c k from positive _ _ _) ready
  refine ⟨j,d,u,?_⟩
  intro t
  rw [intervene]
  split
  · have a := inside_dates p c k j (by omega)
    rw [(both p c k t).1,(both p c k t).2]
    omega
  have a := v (t-j)
  dsimp only at a
  rw [Nat.add_sub_of_le (by omega : j≤t),other_truth,Rings,decide_eq_true_eq] at a
  exact a

theorem coupled_exits (p : Program (m+1)) (c : Key.State (m+1)) (k : Nat)
    (g : divides p c.pc) :
    let x := (encoder p).row (Key.input c k)
    ∃ j, run x j (-3)=true ∧
      (∀ t, alarm.fires (intervene x j t) → ¬alarm.fires (run x t)) ∧
      ((∃ t, bell.fires (intervene x j t)) ↔ ¬bell.eventually x) := by
  obtain ⟨j,_,u,v⟩ := coupling p c k
  refine ⟨j,u,?_,?_⟩
  · exact fun t a b => shifted p c k (((v t).1.mp a).symm.trans ((both p c k t).1.mp b))
  rw [accepts,←different p c k g]
  constructor
  · rintro ⟨t,h⟩
    exact ((v t).2.mp h).2.2
  intro h
  exact ⟨deadline p c k,(v _).2.mpr ⟨Nat.le_refl _,by simp,h⟩⟩

end Stop

end Rule30.Two.Expand.Signal
