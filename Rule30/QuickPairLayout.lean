import Rule30.QuickPair

/-!
The 23 program cells are independent of the two data cells.
Both infinite exteriors are independent of the complete job.
-/
namespace Rule30.Quick.Return.Pair

theorem size (g h : Fin 16) : program g h < 2^23 := by
  exact (show ∀ i j : Fin 16, program i j < 2^23 by decide +kernel) g h

private theorem fixed (a b : Bool) : (0x97d ||| (a.toNat <<< 1) ||| (b.toNat <<< 7))<2^25 := by
  cases a <;> cases b <;> decide

theorem layout (g h : Fin 16) (a b : Bool) (i : Nat) :
    start (seed g h a b) (1+↑i) =
    if i=1 then a else if i=7 then b else if i<25 then (0x97d:Nat).testBit i
    else (program g h).testBit (i-25) := by
  rw [start,right,seed,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases l : i<25
  · rw [decide_eq_false (by omega : ¬25≤i),Bool.false_and,Bool.or_false,if_pos l]
    have p : ∀ v w : Bool, ∀ j : Fin 25,
        (0x97d ||| (v.toNat <<< 1) ||| (w.toNat <<< 7)).testBit j.val =
        if j.val=1 then v else if j.val=7 then w else (0x97d:Nat).testBit j.val := by
      decide +kernel
    exact p a b ⟨i,l⟩
  have u := Nat.lt_of_lt_of_le (fixed a b) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 25≤i))
  rw [Nat.testBit_lt_two_pow u,decide_eq_true (by omega : 25≤i),if_neg l,
    if_neg (by omega : i≠1),if_neg (by omega : i≠7),Bool.true_and,Bool.false_or]

theorem blank (g h : Fin 16) (a b : Bool) {i : Int} (l : 48<i) :
    start (seed g h a b) i=false := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=1+↑k := ⟨(i-1).toNat,by omega⟩
  rw [layout,if_neg (by omega : k≠1),if_neg (by omega : k≠7),if_neg (by omega : ¬k<25)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size g h)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem left_tail (x : Nat) {j : Nat} (l : 8≤j) :
    start x (-↑j)=Quick.code.left.read (j-8) := by
  have e : ∀ k : Fin 7, Quick.code.left.read k.val=(trace (8+k.val)).testBit 4 := by
    decide +kernel
  rw [start,left 4 x (by omega),show (- -↑j:Int).toNat=j by omega,wall,slot,if_neg (by omega)]
  have p : Quick.code.left.read (j-8)=Quick.code.left.read ((j-8)%7) := by
    unfold Period.read
    congr 1
    exact Fin.ext (show (j-8)%7=(j-8)%7%7 by omega)
  rw [p];exact (e ⟨(j-8)%7,by omega⟩).symm

theorem left_panel (x : Nat) (j : Fin 8) :
    start x (-↑j.val) = (0x7d:Nat).testBit j.val := by
  rw [start,left _ _ (by omega),show (- -↑j.val:Int).toNat=j.val by omega]
  exact (show ∀ k : Fin 8, wall 4 k.val=(0x7d:Nat).testBit k.val by decide +kernel) j

end Rule30.Quick.Return.Pair
