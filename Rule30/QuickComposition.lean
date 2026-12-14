import Rule30.QuickLabelCode
import Rule30.QuickDependent
import Rule30.QuickCutoffCode

/-!
Choose g, h and which of the two original inputs to use again.
Sites 2 and 8 contain a and b. Every other cell depends only on
the program. Exactly two outputs are reported over the entire orbit.
-/
namespace Rule30.Quick.Label.Code
open Return.Cutoff (capped)

def limit (g h : Fin 16) (west : Bool) := 8*rounds g h west

def machine (g h : Fin 16) (west a b : Bool) :=
  capped (limit g h west) (seed g h west a b)

theorem composition (g h : Fin 16) (west a b : Bool) :
    limit g h west≤344 ∧
      Circuit (machine g h west a b) (limit g h west)
        (Program.value g a b) (second h west a b) := by
  obtain ⟨p,r,_⟩ := certified h west g a b false
  exact ⟨by unfold limit;omega,circuit r (fun v => (certified h west g a b v).2.2.2)⟩

theorem site (g h : Fin 16) (west a b : Bool) (j : Nat) :
    machine g h west a b (1+↑j) =
    if j=1 then a else if j=7 then b else if j<8 then (0x7d:Nat).testBit j
    else (program g h west).testBit (j-8) := by
  rw [machine,Return.Cutoff.data _ _ _ (by omega),Return.start,right,seed,
    Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases l : j<8
  · rw [decide_eq_false (by omega : ¬8≤j),Bool.false_and,Bool.or_false,if_pos l]
    have e : ∀ u v : Bool, ∀ k : Fin 8,
        (0x7d ||| (u.toNat <<< 1) ||| (v.toNat <<< 7)).testBit k.val =
        if k.val=1 then u else if k.val=7 then v else (0x7d:Nat).testBit k.val := by
      decide +kernel
    exact e a b ⟨j,l⟩
  have e : (0x7d ||| (a.toNat <<< 1) ||| (b.toNat <<< 7))<2^8 := by
    cases a <;> cases b <;> decide
  have f := Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8≤j))
  rw [Nat.testBit_lt_two_pow f,decide_eq_true (by omega : 8≤j),if_neg l,
    if_neg (by omega : j≠1),if_neg (by omega : j≠7),Bool.true_and,Bool.false_or]

theorem apart (g h : Fin 16) (west a b : Bool) (i : Int) :
    machine g h west a b i =
    if i=2 then a else if i=8 then b else machine g h west false false i := by
  by_cases e : i≤0
  · rw [if_neg (by omega : i≠2),if_neg (by omega : i≠8)]
    exact Return.Cutoff.same _ _ _ _ e
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [site,site]
  by_cases k : j=1
  · subst j;rfl
  by_cases l : j=7
  · subst j;rfl
  simp [k,l,show 1+↑j≠(2:Int) by omega,show 1+↑j≠(8:Int) by omega]

set_option maxHeartbeats 2000000 in
theorem size (g h : Fin 16) (west a b : Bool) : seed g h west a b<2^34 := by
  exact (show ∀ p q : Fin 16, ∀ w u v : Bool, seed p q w u v<2^34 by decide +kernel) g h west a b

theorem encoded (g h : Fin 16) (west a b : Bool) :
    (Return.Cutoff.code (limit g h west)).row
      (Return.Cutoff.payload (seed g h west a b) 34) = machine g h west a b :=
  Return.Cutoff.load _ (size g h west a b)

end Rule30.Quick.Label.Code
