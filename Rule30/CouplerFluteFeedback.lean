import Rule30.CouplerFluteNand

/-! Causal control of a second read. With the first input enabled,
overwriting just the generated bit at tick 16 determines the value
reread at tick 32 and every later output in the diagnostic trajectory. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

variable {r s : Bool}

theorem sensor (h : Mount x a r s) :
    run x 16 (a+1)=(!(r && s)) ∧ run x 32 (a+1)=(r && s) ∧
      ∀k,3≤k → run x (16*k) (a+1)=false := by
  have l := nand h 1
  have q := nand h 2
  rw [Call,show 16*1=16 by decide] at l
  rw [Call,show 16*2=32 by decide] at q
  refine ⟨?_,?_,?_⟩
  · cases e : (r && s) <;> cases d : run x 16 (a+1) <;> simp [d,e] at *
  · cases e : (r && s) <;> cases d : run x 32 (a+1) <;> simp [d,e] at *
  intro k g
  cases u : run x (16*k) (a+1) with
  | false => rfl
  | true =>
    have d := (nand h k).mp u
    split at d <;> omega

theorem editWord (x : Row) (a : Int) (k : Nat) :
    word (change x a k (!(run x (16*k) (a+1)))) a 16=
      word (run x (16*k)) a 16 ^^^ 2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,show 2=2^1 by rfl,Nat.testBit_two_pow]
  by_cases d : j<16
  · rw [word_bit _ _ d,word_bit _ _ d]
    by_cases e : j=1
    · subst j
      rw [show a+↑(1:Nat)=a+1 by omega,(edited ..).1]
      cases run x (16*k) (a+1) <;> decide
    rw [(edited ..).2 _ (by omega),decide_eq_false (by omega),Bool.xor_false]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤j)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),decide_eq_false (by omega)]
  rfl

theorem invert (h : Mount x a true s) :
    Answer (change x a 1 (!(run x 16 (a+1)))) a s := by
  have p := received h
  rw [checked,Bool.and_eq_true,if_pos rfl] at p
  apply decode (kept h.1 1 _)
  rw [show 16=16*1 by rfl,editWord]
  exact p.2

theorem writeBack (h : Mount x a true s) (b : Bool) : Answer (change x a 1 b) a b := by
  have v : run x 16 (a+1)=(!s) := by simpa using (sensor h).1
  by_cases e : b=(!s)
  · have z : change x a 1 b=run x 16 := by
      funext i
      rw [change,show 16*1=16 by decide]
      split
      · rename_i d;rw [d,e,v]
      rfl
    rw [z,e]
    simpa using compute h
  have l : b=s := by cases b <;> cases s <;> simp_all
  have q := invert h
  rw [v,Bool.not_not] at q
  rw [l]
  exact q

theorem nextBit (h : Mount x a true s) (b : Bool) :
    run (change x a 1 b) 16 (a+1)=(!b) := by
  have q := signal (writeBack h b) 1
  rw [Call,show 16*1=16 by decide] at q
  cases b <;> cases e : run (change x a 1 _) 16 (a+1) <;> simp_all

theorem nextReport (h : Mount x a true s) (b : Bool) :
    Report (change x a 1 b) a t ↔ t=if b then 12 else 28 := by
  rw [exactTime (kept h.1 1 b)]
  constructor
  · rintro ⟨k,d,p⟩
    rw [signal (writeBack h b)] at d
    cases b <;> simp at d ⊢ <;> omega
  intro l
  refine ⟨_,(signal (writeBack h b) _).mpr rfl,?_⟩
  cases b <;> simp at l ⊢ <;> omega

end Rule30.Coupler.Flute
