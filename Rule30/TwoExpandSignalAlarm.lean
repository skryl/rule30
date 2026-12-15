import Rule30.TwoExpandSignalWords

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

set_option maxRecDepth 6000

def alarm : Detector :=
  ⟨-200,List.ofFn (fun i : Fin 202 =>
    if i.val=201 then true else marker.testBit (200-i.val)),by simp⟩

theorem alarm_iff :
    alarm.fires x ↔ (∀ i : Nat, i≤200 → x (-↑i)=marker.testBit i) ∧ x 1=true := by
  constructor
  · intro h
    refine ⟨?_,h ⟨201,by simp [alarm]⟩⟩
    intro i le
    have k := h ⟨200-i,by simp [alarm];omega⟩
    simp only [alarm,List.get_eq_getElem,List.getElem_ofFn,if_neg (by omega : 200-i≠201),
      show 200-(200-i)=i by omega,show (-200:Int)+↑(200-i:Nat)= -↑i by omega] at k
    exact k
  rintro ⟨h,e⟩ ⟨i,hi⟩
  simp only [alarm,List.length_ofFn] at hi
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i u
    rw [u]
    exact e
  rw [show (-200:Int)+↑i= -↑(200-i:Nat) by omega]
  exact h (200-i) (by omega)

def evolves (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => cycle (evolves z t)

/-- The eastern boundary of the computed triangle need not match the row. -/
theorem tracked (u : ∀ i : Nat,i<384 → x (-↑i)=z.testBit i)
    (t i : Nat) (l : t≤i) (w : i+t<384) :
    run x t (-↑i)=(evolves z t).testBit i := by
  induction t generalizing i with
  | zero => exact u i w
  | succ t ih =>
    rw [run,Rule30.step,show -(i:Int)-1= -↑(i+1:Nat) by omega,
      show -(i:Int)+1= -↑(i-1:Nat) by omega,ih (i+1) (by omega) (by omega),
      ih i (by omega) (by omega),ih (i-1) (by omega) (by omega)]
    simp [localRule,evolves,cycle,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,show 1≤i by omega,Nat.add_comm]

theorem tests_ok (z t : Nat) :
    tests z t=true ↔ ∀ i,t≤i → i≤200 → z.testBit i=marker.testBit i := by
  rw [tests,beq_iff_eq]
  constructor
  · intro h i l w
    have e := congrArg (fun u : Nat => u.testBit (i-t)) h
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor,
      show t+(i-t)=i by omega,decide_eq_true (by omega : i-t<201-t),
      Bool.true_and,Nat.zero_testBit] at e
    cases a : z.testBit i <;> cases b : marker.testBit i <;> simp_all
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor,Nat.zero_testBit]
  by_cases e : i<201-t
  · rw [h _ (by omega) (by omega)]
    simp
  simp [e]

theorem absent {i t : Nat} (h : dark (evolves z t) t k=true)
    (v : t≤i) (l : i<t+k) : tests (evolves z i) i=false := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    simp only [dark,Bool.and_eq_true,Bool.not_eq_true] at h
    by_cases e : t=i
    · subst t; simpa using h.1
    exact ih (t:=t+1) h.2 (by omega) (by omega)

end Rule30.Two.Expand.Signal
