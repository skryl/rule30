import Rule30.LampLoopRun

/-!
A separate sensitivity test changes a data cell on the written row.
The comparison starts with both copies intact in a valid enabled
configuration. One of the two sites adjacent to the register suffices.
-/
namespace Rule30.Quick.LampLoop

open LampNand (transferOf)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 40000000

private abbrev Twice (x : Nat) : Prop := mark x=false ∧ mark (Quick.next x)=false

private theorem table : ∀ i : Fin 4, ∀ j : Fin 512,
    let x := 3+4*(i.val+4*j.val)
    transferOf false (Quick.next x)=true → Twice (x ^^^ 4) ∨ Twice (x ^^^ 8) := by
  decide +kernel

variable {x y : Nat} {u : Row}

private theorem preserve (a : Agree x y 13) (n : Nat) :
    Twice (x ^^^ n) ↔ Twice (y ^^^ n) := by
  have p : Agree (x ^^^ n) (y ^^^ n) 13 := by
    intro i h
    rw [Nat.testBit_xor,Nat.testBit_xor,a i h]
  have b : Agree (Quick.next (x ^^^ n)) (Quick.next (y ^^^ n)) 5 := p.sweep
  unfold Twice
  rw [p.mark (by decide),b.mark (by decide)]

private theorem change (a : Pace.Active x) (d : transferOf false (Quick.next x)=true) :
    Twice (x ^^^ 4) ∨ Twice (x ^^^ 8) := by
  let y := x%2^13
  have r : Agree x y 13 := Agree.truncate x 13
  have e : y%4=3 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 4=2^2 by decide,Nat.testBit_mod_two_pow]
    match i with
    | 0 => exact (r 0 (by decide)).symm.trans a.2
    | 1 => exact (r 1 (by decide)).symm.trans (a.1.1.trans a.2)
    | j+2 =>
      rw [decide_eq_false (by omega),Bool.false_and]
      exact (Nat.testBit_lt_two_pow (by
        have : 2^2≤2^(j+2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega : 3<2^(j+2))).symm
  have b : Agree (Quick.next x) (Quick.next y) 5 := r.sweep
  have v : transferOf false (Quick.next y)=true := by
    unfold transferOf transfer enable augend addend at d ⊢
    rw [←b 0 (by decide),←b 2 (by decide),←b 3 (by decide),←b 4 (by decide),d]
  have l : y<8192 := Nat.mod_lt _ (by decide)
  have k := table ⟨(y/4)%4,by omega⟩ ⟨y/16,by omega⟩
  dsimp only at k
  rw [show 3+4*((y/4)%4+4*(y/16))=y by omega] at k
  rw [preserve r,preserve r]
  exact k v

/-- A single-site comparison. -/
def alter (i : Int) (u : Row) : Row := fun j => if j=i then !u i else u j

theorem alter_row (x k : Nat) : alter (1+↑k) (row x)=row (x ^^^ 2^k) := by
  funext j
  by_cases neg : j≤0
  · rw [alter,if_neg (by omega),row,left _ _ neg,left _ _ neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [alter,row,right,right,right,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases hi : i=k
  · subst i
    simp
  rw [if_neg (by omega)]
  simp [hi,Ne.symm hi]

/-- Only a data site is touched. The new row is a valid active
input with the same register. Both instructions are now short. -/
def Sensitive (u : Row) : Prop :=
  ∃ i : Int, (i=3 ∨ i=4) ∧
    (∃ y, Pace.Active y ∧ alter i u=row y) ∧
    Short (alter i u) ∧ Short (run (alter i u) 8)

private theorem twice (a : Pace.Active x) (p : Twice x) :
    Short (row x) ∧ Short (run (row x) 8) := by
  have e : enable (Quick.next x)=true := by
    rw [a.1.update]
    change (!mark x)=true
    rw [p.1]
    rfl
  rw [a.1.pass]
  exact ⟨short a p.1,short ⟨a.1.next,e⟩ p.2⟩

theorem sensitive (a : Pace.Active x) (d : transferOf false (Quick.next x)=true) :
    Sensitive (row x) := by
  obtain p|p := change a d
  · have q : Pace.Active (x ^^^ 4) := by
      have r : (x ^^^ 4).testBit 0=true := by
        rw [Nat.testBit_xor,show (4:Nat).testBit 0=false by decide,Bool.xor_false]
        exact a.2
      refine ⟨⟨?_,fun h => (Bool.noConfusion (h.symm.trans r))⟩,r⟩
      rw [Nat.testBit_xor,show (4:Nat).testBit 1=false by decide,Bool.xor_false,r]
      exact a.1.1.trans a.2
    have e : alter 3 (row x)=row (x ^^^ 4) := alter_row x 2
    refine ⟨3,Or.inl rfl,⟨_,q,e⟩,?_⟩
    rw [e]
    exact twice q p
  have q : Pace.Active (x ^^^ 8) := ⟨flipped a.1,(same x).trans a.2⟩
  have e : alter 4 (row x)=row (x ^^^ 8) := alter_row x 3
  refine ⟨4,Or.inr rfl,⟨_,q,e⟩,?_⟩
  rw [e]
  exact twice q p

end Rule30.Quick.LampLoop
