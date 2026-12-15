import Rule30.CompassBellCrestRelayCell

/-!
Even the broad five-bit Flare invariant narrows to a single word
after one complete passage. This gives a fresh physical pin at
the lower end after arbitrarily many passes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Queue.Flare
open Center.Reverse (word)

private def tight (k : Nat) : Nat :=
  [0x54555455,0xc9c948c9,0x6860486,0x45454544,
    0x41414040,0x6042404,0x10101100,0x20802080,
    0x20202,0x44044004,0x40404040,0x4040404,
    0x40404000,0x40004,0x20002000,0x200020,
    0x1000100,0x10001000,0x8000,0x20002,
    0x100010,0x40404000,0x80,0x1000100,
    0x2000000,0x8000,0x1].getD k 0

set_option maxHeartbeats 2000000 in
private theorem valid : ∀ j : Fin 26,
    Valid (Queue.Flare.phase j.val) (decide (j.val%2=1)) 5
      (tight j.val) (tight (j.val+1)) := by
  decide +kernel

variable {x : Row} {a : Int}

private theorem stage (h : Wave x a 0) (t : Nat) (e : t≤26) :
    Band (run x t) (center a t) (Queue.Flare.phase t) 5 (tight t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have v := (ih (by omega)).next (valid ⟨t,by omega⟩)
    have b : center a t-back (decide (t%2=1))=center a (t+1) := by
      unfold center back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    have c : Queue.Flare.phase t+39-back (decide (t%2=1))=Queue.Flare.phase (t+1) := by
      unfold Queue.Flare.phase back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    rw [run,←b,←c]
    exact v

private theorem narrowed {y : Row}
    (g : Band x (center a 25) (Queue.Flare.phase 25) 5 (tight 25))
    (e : Band y (center a 26) (Queue.Flare.phase 26) 5 (tight 26)) :
    x (a-13+3)=true ∧ word y (a-13) 4=0 ∧ Wave y (a-13) 0 := by
  rw [show center a 25=a-12 by unfold center;omega] at g
  rw [show center a 26=a-13 by unfold center;omega] at e
  have v : ∀ j : Fin 32,(tight 25).testBit j.val=true → j.val.testBit 2=true := by
    decide +kernel
  have w : ∀ j : Fin 32,(tight 26).testBit j.val=true → j.val=0 := by
    decide +kernel
  have z : (word x (a-12) 5).testBit 2=true := v ⟨word x (a-12) 5,Center.Reverse.short x (a-12) 5⟩ g.2
  rw [Center.word_bit _ _ (by decide),show a-12+↑(2:Nat)=a-13+3 by omega] at z
  have r : word y (a-13) 5=0 := w ⟨word y (a-13) 5,Center.Reverse.short y (a-13) 5⟩ e.2
  refine ⟨z,?_,?_⟩
  · rw [←Center.Reverse.crop,r]
  rw [Wave,show center (a-13) 0=a-13 by unfold center;omega]
  exact ⟨e.1.phase (by decide),by rw [r];decide⟩

theorem progress (h : Wave x a 0) :
    run x 25 (a-13+3)=true ∧ word (run x 26) (a-13) 4=0 ∧ Wave (run x 26) (a-13) 0 :=
  narrowed (stage h 25 (by decide)) (stage h 26 (by decide))

theorem transport (h : Wave x a 0) (k : Nat) :
    Wave (run x (26*k)) (a-13*↑k) 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,show a-13*↑(k+1:Nat)=a-13*↑k-13 by omega]
    exact (progress ih).2.2

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
