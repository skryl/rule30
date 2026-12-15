import Rule30.TwoExpandSignalExchange

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

open Key (Program)
variable {m : Nat}

def otherSlot (q : Fin m) (n : Nat) (i : Instr (Fin m)) :=
  if Key.short n i then Key.lastSlot q n i else Key.firstSlot n i

theorem displaced (q : Fin m) (n : Nat) (i : Instr (Fin m)) (l : 0<n) :
    otherSlot q n i≠Key.slot q n i := by
  have a := Key.room q i l
  unfold otherSlot Key.slot
  split <;> omega

set_option maxHeartbeats 700000 in
theorem fork (s : Switch) (q : Fin m) (i : Instr (Fin m)) (l : 0<n)
    (h : Live x 0 true (chain s (Key.stream q n i))) :
    ∃ j, (j+177=177*179*Key.firstSlot n i ∨ j+354=177*179*Key.firstSlot n i) ∧
      run x j (-3)=true ∧
      ∀ t, let z := run (change (run x j)) t
           (alarm.fires z ↔ j+t=177*179*otherSlot q n i) ∧
           (bell.fires z ↔ Rings (s.value (!Key.short n i)) (time s (Key.stream q n i)) (j+t)) := by
  have e := Key.room q i l
  obtain ⟨j,d,u,v⟩ := exchange (Key.pattern i) s (179*Key.firstSlot n i-1)
    (177*(Key.lastSlot q n i-Key.firstSlot n i-1)-1) h
  rw [Key.verdict i l] at d
  refine ⟨177*j,?_,u,?_⟩
  · cases a : Key.short n i <;> simp [lead,a] at d <;> omega
  intro t
  have a := v t
  dsimp only at a ⊢
  rw [Key.verdict i l] at a
  refine ⟨a.1.trans ?_,a.2⟩
  unfold otherSlot
  cases Key.short n i <;> simp <;> omega

def other (p : Program m) (c : Key.State m) (k : Nat) :=
  label c.pc (!Key.short (magnitude c k) (p c.pc)) (p c.pc)

def divides (p : Program m) (q : Fin m) :=
  (p (label q true (p q))=.halt ↔ p (label q false (p q))≠.halt)

theorem different (p : Program m) (c : Key.State m) (k : Nat) (g : divides p c.pc) :
    p (other p c k)=.halt ↔ ¬stopped p (Two.step p c) := by
  rw [other,stopped,←chosen_label p c k]
  cases Key.short (magnitude c k) (p c.pc)
  · exact g
  unfold divides at g
  simpa using (not_congr g).symm

end Stop

end Rule30.Two.Expand.Signal
