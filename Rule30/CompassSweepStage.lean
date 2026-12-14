import Rule30.CompassSweepGate

/-!
The receiver write and both raw readings are inside the stage.
The tentative result controls whether the very next address is
visited on a promotion. All records above that write survive to
the next stage, including its two operands.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (state index)
open Ruler (frame)

variable (q : Panel)

theorem window (j : Nat) :
    q.actionTime j<q.sample j 0 ∧ q.sample j 0<q.sample j 1 ∧ q.sample j 1<q.last j := by
  have a := (q.timely j).2
  have p := Nat.two_pow_pos j
  have k := q.e.positive q.i
  unfold sample last
  refine ⟨Nat.lt_of_le_of_lt a (Nat.mul_lt_mul_of_pos_left ?_ k),
    Nat.mul_lt_mul_of_pos_left ?_ k,Nat.mul_lt_mul_of_pos_left ?_ k⟩
  · omega
  · simp only [Nat.mul_succ, Nat.add_zero, Nat.pow_succ];omega
  unfold shift Chime.fast
  cases q.lane j 1 <;> simp [Nat.pow_succ] <;> omega

theorem stage {n j : Nat} (h : j=index n) :
    let x := q.row n
    let y := q.load x j
    let z := q.result x j
    q.actionTime j<q.sample j 0 ∧ q.sample j 1<q.time n ∧
      y (q.selector j)=true ∧ z=(!y (q.receiver j)) ∧
      (y (q.receiver j) ^^ q.bias j)=(state n).record j ∧
      (z ^^ q.bias j)=(!(state n).record j) ∧
      q.peer x j=(state n).record (j+1) ∧
      q.test x j=((state n).record j ^^ (state n).record (j+1)) ∧
      q.test x j=decide (j<target n) := by
  obtain ⟨a,b,c,d⟩ := q.physical h
  exact ⟨(q.window j).1,Nat.lt_of_lt_of_le (q.window j).2.2 (q.bound h),
    a,b,c,d.trans (q.tentative h),q.operand h,q.decision h⟩

theorem feeds {n j : Nat} (h : j=index n) :
    let x := q.row n
    let y := frame x (q.delay j)
    let z := q.result x j ^^ q.bias j
    y (q.tap (j+1))=z ∧ z=decide (j+1=index (n+2^j)) ∧
      (∀ i>j, (state (n+2^j)).record i=(state n).record i) := by
  have a : Chime.middle j=2^j+2^(j+1)*(16+8*j) := by
    rw [Chime.middle,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm _ (2*(16+8*j)),
      show 2*(16+8*j)=32+16*j by omega,Nat.add_mul,Nat.add_mul]
    omega
  have v := (q.physical h).2.2.2
  have u := (Gray.promoted h).2
  rw [Gray.switch,Gray.change,decide_eq_true h,Bool.xor_true] at u
  dsimp only
  refine ⟨?_,v.trans ((q.tentative h).trans u.symm),?_⟩
  · rw [v,delay,a,Chime.Panel.latch,Chime.Panel.pulse,Chime.Panel.row,q.offset,
      q.offset,←Nat.add_assoc,q.stride,decide_eq_false (by omega),Bool.xor_false]
  intro i hi
  rw [Gray.restoredInterval h,decide_eq_false (by omega),decide_eq_false (by omega)]
  simp

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
