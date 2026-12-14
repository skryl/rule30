import Rule30.QuickLibraryPulseLoopLate

/-!
At the second probe, resetting only the nine-cell register to either
value keeps the independent operand readable. The rest of the row
is identical in the comparison. The main execution uses no reset.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop.Late
open Plan.Packed

set_option exponentiation.threshold 4096

private theorem as_bits (a d : Bool) (j : Nat) :
    (input a d).testBit j =
      (if j=554 then a else if j=1791 then d else (673:Nat).testBit j) := by
  have rep : input a d=673 ||| (if a then 2^554 else 0) ||| (if d then 2^1791 else 0) := by
    cases a <;> cases d <;> decide +kernel
  rw [rep]
  by_cases x : j=554
  · subst j; cases a <;> cases d <;> decide +kernel
  by_cases y : j=1791
  · subst j; cases a <;> cases d <;> decide +kernel
  rw [Nat.testBit_or,Nat.testBit_or,if_neg x,if_neg y]
  have p : (2^554:Nat).testBit j=false := by rw [Nat.testBit_two_pow];simp [x,Ne.symm x]
  have q : (2^1791:Nat).testBit j=false := by rw [Nat.testBit_two_pow];simp [y,Ne.symm y]
  split <;> split <;> simp only [Nat.zero_testBit,p,q,Bool.or_false]

theorem literal (a d : Bool) (j : Int) :
    row a d j=(if j=554 then a else if j=1791 then d else row false false j) := by
  by_cases lt : j<0
  · simp only [row,start,seed,if_pos lt,if_neg (by omega : j≠554),if_neg (by omega : j≠1791)]
  simp only [row,start,seed,if_neg lt,as_bits,show (j.toNat=554)↔j=554 by omega,
    show (j.toNat=1791)↔j=1791 by omega]
  split <;> simp_all

private theorem atStation (a d : Bool) :
    run (row a d) 5720=seed (tape scanner 110) (state a d) :=
  orbit scanner (register a d) 110

private theorem stored (a d : Bool) : (state a d).testBit 2=a := by
  have e := congrArg (fun x : Nat => x.testBit 2) (data a d)
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (by decide : 2<23),Bool.true_and] at e
  rw [e]
  cases a <;> cases d <;> decide

theorem sample (a d : Bool) : sense (state a d)=(a || d) := by
  rw [sense_low,data]
  cases a <;> cases d <;> decide +kernel

theorem operand (a d : Bool) : response (state a d >>> 10)=d := by
  rw [response,sense_low]
  have low (x : Nat) :
      load false (x >>> 10) % 2^23=load false ((x%2^23) >>> 10) % 2^23 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i<10
    · rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,load_low _ _ h,load_low _ _ h]
    obtain ⟨j,rfl⟩ : ∃ j, i=10+j := ⟨i-10,by omega⟩
    simp only [Nat.testBit_mod_two_pow,load_high,Nat.testBit_shiftRight,←Bool.and_assoc,Bool.and_self]
  rw [low,data]
  cases a <;> cases d <;> decide +kernel

theorem two_reads (a d : Bool) :
    let x := row a d
    run x 5668 2=false ∧ run x 5680 10=a ∧ run x 5694 2=a ∧ run x 5707 2=(!a) ∧
    run x 5720 2=a ∧ run x 5732 10=(a || d) ∧
    run x 5746 2=(!a && d) ∧ run x 5759 2=(!(!a && d)) ∧ run x 5772 2=(!a && d) := by
  let x := row a d
  have e := running scanner (register a d) 109
  have l : 5668<52*arrival a d := by cases a <;> cases d <;> decide
  have f : control scanner (input a d) 109=false := by
    cases v : control scanner (input a d) 109 with
    | false => rfl
    | true => exact False.elim ((earliest a d).2 _ l (e.report.mpr ⟨rfl,v⟩))
  have z : run x 5668 2=false := e.control.trans f
  have b : run x 5720 2=a := (running scanner (register a d) 110).control.trans (stored a d)
  have p : run x 5694 2=(!run x 5668 2 && run x 5680 10) ∧
      run x 5707 2=(!run x 5694 2) ∧ run x 5720 2=run x 5694 2 :=
    feedback scanner (register a d) 109 rfl
  rw [z,b,Bool.not_false,Bool.true_and] at p
  have q : run x 5746 2=(!run x 5720 2 && run x 5732 10) ∧
      run x 5759 2=(!run x 5746 2) ∧ run x 5772 2=run x 5746 2 :=
    feedback scanner (register a d) 110 rfl
  have r : run x 5732 10=(a || d) := by
    have s := (running scanner (register a d) 110).probe.1.trans (sample a d)
    rw [←run_add] at s
    exact s
  rw [b,r,show (!a && (a || d))=(!a && d) by cases a <;> rfl] at q
  exact ⟨z,p.1.symm.trans p.2.2.symm,p.2.2.symm,p.2.1.trans (congrArg Bool.not p.2.2.symm),
    b,r,q.1,q.2.1.trans (congrArg Bool.not q.1),q.2.2.trans q.1⟩

def replace (v : Bool) (x : Nat) := join 1 9 (tag v) (x >>> 9)
def changed (a d v : Bool) := seed (tape scanner 110) (replace v (state a d))

private theorem kept (v : Bool) (w i : Nat) (hi : 9≤i) :
    (replace v w).testBit i=w.testBit i := by
  simpa [replace,bit,Nat.testBit_shiftRight,show 9+(i-9)=i by omega] using
    (join_right (L:=1) (x:=tag v) (y:=w >>> 9) (n:=9) (i:=i) (j:=0) hi)

theorem unchanged (a d v : Bool) (j : Int) (outside : j<0 ∨ 9≤j) :
    changed a d v j=run (row a d) 5720 j := by
  rw [atStation,changed,seed,seed]
  split
  · rfl
  exact kept _ _ _ (by omega)

private theorem replaced (a d v : Bool) : Reg v (replace v (state a d)) := by
  have low (w : Nat) : replace v w % 2^(len v)=replace v (w%2^23) % 2^(len v) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases l : i<9
    · have h (z : Nat) : (replace v z).testBit i=(tag v).testBit i := by
        simpa [replace,bit] using
          (join_left (L:=1) (n:=9) (x:=tag v) (y:=z >>> 9) (j:=0) (by decide) l)
      rw [h,h]
    rw [kept _ _ _ (by omega), kept _ _ _ (by omega),Nat.testBit_mod_two_pow]
    by_cases t : i<len v
    · rw [decide_eq_true (by cases v <;> simp [len] at t <;> omega : i<23),Bool.true_and]
    simp [t]
  rw [Reg,low,data]
  cases v <;> cases a <;> cases d <;> decide

theorem comparison (a d v : Bool) :
    let y := changed a d v
    y 2=v ∧ run y 26 2=(!v && d) ∧ run y 52 2=(!v && d) ∧
    ∀ k, Reg (control scanner (replace v (state a d)) k)
      (word scanner (replace v (state a d)) k) := by
  have h := replaced a d v
  have e := staged scanner 110 h
  have z : replace v (state a d) >>> 10=state a d >>> 10 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,kept _ _ _ (by omega)]
  have b := h.probed
  rw [z,operand] at b
  have q : run (changed a d v) 52 2=(!v && d) := (e.armed.atTime 52 2).trans b
  exact ⟨e.control,e.probe.2.2.2.symm.trans q,q,h.repeated scanner⟩

end Rule30.Quick.Seven.Library.Pulse.Loop.Late
