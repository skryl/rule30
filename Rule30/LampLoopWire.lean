import Rule30.LampLoopWrite

/-!
One physical register copy, eight ticks before a zero transfer, controls
a complementary pair at sites four and five. Reversing just this copy
preserves the next instruction date. On that date it reverses the first
NAND input, keeping the second high.
-/
namespace Rule30.Quick.LampLoop

open LampNand (transferOf)
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

/-- Two enabled copies, a low third site and complementary data. -/
abbrev Pair (x : Nat) (b : Bool) : Prop :=
  x.testBit 0=true ∧ x.testBit 1=true ∧ x.testBit 2=false ∧
    x.testBit 3=b ∧ x.testBit 4=(!b)

private theorem table : ∀ a : Fin 8, ∀ z : Fin 1024,
    let x := a.val+8*z.val
    Ready x →
    transferOf false (Quick.next x) = true →
    (sweep (x ^^^ 1) 7).testBit 0=false ∧ Pair (Quick.next (x ^^^ 1)) true := by
  decide +kernel

variable {x : Nat} {b : Bool}

theorem Pair.ready (p : Pair x b) : Ready x :=
  ⟨p.2.1.trans p.1.symm,fun _ => p.2.2.1⟩

theorem Pair.transfers (p : Pair x b) : transferOf b x=true := by
  obtain ⟨a,_,d,e,f⟩ := p
  cases b <;> simp [transferOf,transfer,enable,augend,addend,a,d,e,f]

theorem Pair.operands (p : Pair x b) : Pace.input x 3=(!b) ∧ Pace.input x 4=true := by
  obtain ⟨_,a,d,e,f⟩ := p
  change localRule (x.testBit 1) (x.testBit 2) (x.testBit 3) = _ ∧
    localRule (x.testBit 2) (x.testBit 3) (x.testBit 4) = _
  cases b <;> simp [localRule,a,d,e,f]

theorem pair (h : Ready x) (d : transferOf false x=true) : Pair x false := by
  simp [transferOf,transfer,enable,augend,addend] at d
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := d
  have en : x.testBit 0 = true := by simpa using a
  exact ⟨en,h.1.trans en,b,e,c.resolve_left (by simp [e])⟩

/-- The proof table needs thirteen sites, the backward cone of site
five over a full round, plus the known left boundary. -/
theorem comparison (h : Ready x) (d : transferOf false (Quick.next x)=true) :
    (sweep (x ^^^ 1) 7).testBit 0=false ∧ Pair (Quick.next (x ^^^ 1)) true := by
  let y := x % 2^13
  have a : Agree x y 13 := Agree.truncate x 13
  have h' : Ready y := Agree.ready (x:=y) (y:=x) (b:=13)
    (fun i l => (a i l).symm) (by decide) h
  have k : Agree (Quick.next x) (Quick.next y) 5 := a.sweep
  have d' : transferOf false (Quick.next y)=true := by
    unfold transferOf transfer enable augend addend at d ⊢
    rw [←k 0 (by decide),←k 2 (by decide),←k 3 (by decide),←k 4 (by decide),d]
  have b : Agree (x ^^^ 1) (y ^^^ 1) 13 := by
    intro i l
    rw [Nat.testBit_xor,Nat.testBit_xor,a i l]
  have c : Agree (sweep (x ^^^ 1) 7) (sweep (y ^^^ 1) 7) 6 := b.sweep
  have g : Agree (Quick.next (x ^^^ 1)) (Quick.next (y ^^^ 1)) 5 := b.sweep
  unfold Pair
  rw [c 0 (by decide),g 0 (by decide),g 1 (by decide),g 2 (by decide),
      g 3 (by decide),g 4 (by decide)]
  have e : y < 8192 := Nat.mod_lt _ (by decide)
  have r := table ⟨y%8,by omega⟩ ⟨y/8,by omega⟩
  dsimp only at r
  rw [show y%8+8*(y/8)=y by omega] at r
  exact r h' d'

/-- Only the first register copy is disturbed in the comparison. -/
def reverse (u : Row) : Row := fun i => if i=1 then !u 1 else u i

theorem reverse_row (x : Nat) : reverse (row x)=row (x ^^^ 1) := by
  funext j
  by_cases neg : j≤0
  · rw [reverse,if_neg (by omega),row,left _ _ neg,left _ _ neg]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [reverse,row,right,right,Nat.testBit_xor,
    show (1:Nat)=2^0 by decide,Nat.testBit_two_pow]
  by_cases hi : i=0
  · subst i
    rw [if_pos (by decide)]
    change (!x.testBit 0) = _
    simp
  rw [if_neg (by omega)]
  simp [hi,Ne.symm hi]

/-- The comparison breaks equality of the register copies at its
start. The wall still sees the required zero at the exceptional tick. -/
theorem passes (h : Ready x) (d : transferOf false (Quick.next x)=true) :
    ∀ n ≤ 8, run (reverse (row x)) n=state n (sweep (x ^^^ 1) n) := by
  intro n hn
  rw [reverse_row]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih (by omega),one,sweep]
    intro e
    rw [show n=7 by omega]
    exact (comparison h d).1

theorem rejoins (h : Ready x) (d : transferOf false (Quick.next x)=true) :
    run (reverse (row x)) 8=row (Quick.next (x ^^^ 1)) ∧ Pair (Quick.next (x ^^^ 1)) true :=
  ⟨passes h d 8 (by decide),(comparison h d).2⟩

end Rule30.Quick.LampLoop
