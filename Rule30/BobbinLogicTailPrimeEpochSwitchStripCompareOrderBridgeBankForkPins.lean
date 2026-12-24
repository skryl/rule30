import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkMemory

/-! A nine-site switch on zeros. The control at 3 chooses the
first permanent location of the data originally at 8. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
open Carrier (ray Agree)
open Clock (Returns)

def code (q r : Bool) := 0x73+8*q.toNat+256*r.toNat

def input (q r : Bool) := tape (code q r)

theorem literal (q r : Bool) : input q r 3=q ∧ input q r 8=r := by
  cases q <;> cases r <;> decide +kernel

theorem finite (q r : Bool) (i : Int) (l : i<0 ∨ 8<i) : input q r i=false := by
  rw [input,tape]
  split
  · rfl
  apply Nat.testBit_lt_two_pow
  have f : code q r<2^9 := by cases q <;> cases r <;> decide
  exact Nat.lt_of_lt_of_le f (Nat.pow_le_pow_right (by decide) (by omega))

theorem shared (q r a b : Bool) (i : Int) (c : i≠3) (d : i≠8) :
    input q r i=input a b i := by
  by_cases l : i<0 ∨ 8<i
  · rw [finite _ _ i l,finite _ _ i l]
  have g : ∀u v : Bool,∀j : Fin 8,j.val≠3 →
      input u v j.val=input false false j.val := by decide +kernel
  have e (u v : Bool) : input u v i=input false false i := by
    rw [show i=↑i.toNat by omega]
    exact g u v ⟨i.toNat,by omega⟩ (by simp;omega)
  exact (e q r).trans (e a b).symm

theorem move (q r : Bool) :
    ray (input q r) 2 7=(!q) ∧ ray (input q r) 2 8=(!r) ∧
    ray (input q r) 3 8=(if q then r else true) ∧
    ray (input q r) 4 8=(q && r) := by
  cases q <;> cases r <;> decide +kernel

theorem restart (q r : Bool) :
    Returns (input q r) 29 36 8 ∧ Returns (input q r) 8 4 4 := by
  have a : word (code q r) (36+8) 30=word (code q r) 36 30 := by
    cases q <;> cases r <;> decide +kernel
  have b : word (code q r) (4+4) 9=word (code q r) 4 9 := by
    cases q <;> cases r <;> decide +kernel
  exact ⟨returns a,returns b⟩

theorem early (q : Bool) : Agree 7 (input q false) (input q true) := by
  have f : word (code q false) 0 8=word (code q true) 0 8 := by cases q <;> decide
  have h := same f
  intro i l
  simpa only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero,input] using h i l

theorem near (u : Nat) : Address (input true false) (input true true) u 8 := by
  have c (r : Bool) : Returns (input true r) 8 0 4 := by
    have e : word (code true r) (0+4) 9=word (code true r) 0 9 := by
      cases r <;> decide +kernel
    exact returns e
  exact permanent (t:=0) ⟨(early true).after 0,by decide⟩ (c false) (c true)
    (by decide) (Nat.zero_le _)

theorem erased (u : Nat) (l : 3≤u) : Agree 8 (ray (input false false) u)
    (ray (input false true) u) := by
  have e : word (code false false) 3 9=word (code false true) 3 9 := by decide +kernel
  exact common (same e) l

theorem preciseSmall (q : Bool) (u : Nat) :
    ray (input q false) u 8≠ray (input q true) u 8 ↔ u<3 ∨ q=true := by
  cases q with
  | true => exact ⟨fun _ => Or.inr rfl,fun _ => (near u).2⟩
  | false =>
    constructor
    · intro w
      by_cases b : u<3
      · exact Or.inl b
      exact False.elim (w (erased u (by omega) _ (Int.le_refl _)))
    intro b
    have g : Address (input false false) (input false true) u 8 :=
      before (t:=2) ((early false).after u) (by simp at b;omega) (by decide +kernel)
    exact g.2

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
