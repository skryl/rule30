import Rule30.TwoExpandSignalAlarm

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

theorem only_start {t span : Nat} (p : ∀ i : Nat,i<384 → x (-↑i)=z.testBit i)
    (q : dark (cycle z) 1 (span-1)=true) (short : span≤179) (l : t<span) :
    alarm.fires (run x t) ↔ t=0 ∧ tests z 0=true ∧ x 1=true := by
  rw [alarm_iff]
  cases t with
  | zero =>
    simp only [run,true_and,tests_ok,Nat.zero_le,forall_const]
    exact and_congr_left' (forall_congr' fun i =>
      forall_congr' fun (e : i≤200) => by rw [p _ (by omega)])
  | succ t =>
    have e := absent (t:=1) (k:=span-1) (z:=z) (i:=t+1) q (by omega) (by omega)
    constructor
    · intro h
      exfalso
      have u : tests (evolves z (t+1)) (t+1)=true := by
        rw [tests_ok]
        intro i a d
        rw [←tracked p (t+1) i a (by omega)]
        exact h.1 i d
      simp [u] at e
    · rintro ⟨h,_⟩
      omega

theorem pulse {a d c : Mode} (u : Live x 0 b (tape a d c y))
    (t : Nat) (l : t<(cmd a).ticks) :
    alarm.fires (run x t) ↔ t=0 ∧ a=.flip ∧ d=.hold ∧ b=true := by
  have h := verify a d c
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  have p (i : Nat) (f : i<384) : x (-↑i)=(word a d c).testBit i := by
    rw [check_ok a d c y _ _ h.1.1 i f,←u.left i,Int.zero_sub]
  have f : x 1=b := u.read
  rw [only_start p h.2 (by cases a <;> decide) l,h.1.2,decide_eq_true_eq,f,
    and_assoc]

end Rule30.Two.Expand.Signal
