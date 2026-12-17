import Rule30.LampLoopData

/-!
A short instruction followed by a long one necessarily changes data
at sites three through five. Restoring any changed bit in those cells
on the new row, with both register copies intact, cancels the alarm.
-/
namespace Rule30.Quick.LampLoop

open LampNand (transferOf)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x : Nat} {u v : Row}

theorem Short.copies (p : Short u) :
    run u 8 1=true ∧ run u 8 2=true := by
  have a := p.computes.2.2.2.1.trans p.answer
  have b := p.computes.2.2.2.2.1.trans p.answer
  rw [←run_add] at a b
  exact ⟨a,b⟩

theorem Short.fast (p : Short u) :
    ¬alarm.fires (run u 7) ∧ Pace.clocked.fires (run u 9) := by
  have a := p.computes.2.2.1
  rw [p.answer,←run_add] at a
  have q := (gate_iff _ _).mp a
  have b := p.computes.2.2.2.2.2
  rw [p.answer] at b
  have f := (b 8 (by decide) (by decide)).mpr rfl
  rw [←run_add] at f
  refine ⟨?_,f⟩
  intro g
  have z := (gate_iff _ _).mp g
  exact Bool.noConfusion (q.2.2.symm.trans z.2.2)

theorem Short.shorter (p : Short u) :
    (gate true).fires (run u 7) ∧
    ∀ t, 0<t → t≤8 → (Pace.clocked.fires (run u (1+t)) ↔ t=8) := by
  have a := p.computes.2.2.1
  have b := p.computes.2.2.2.2.2
  rw [p.answer,←run_add] at a
  rw [p.answer] at b
  exact ⟨a,fun t l r => by rw [run_add];exact b t l r⟩

/-- A changed data site exists. Every such site in this three-cell
range is individually decisive. The comparison puts its old value back. -/
structure Fresh (u v : Row) : Prop where
  changed : ∃ i : Int, 3≤i ∧ i≤5 ∧ u i≠v i
  restore : ∀ i : Int, 3≤i → i≤5 → u i≠v i →
    alter i v i=u i ∧ (∃ y, Pace.Active y ∧ alter i v=row y) ∧
    Short (alter i v) ∧ ¬alarm.fires (run (alter i v) 7) ∧
    Pace.clocked.fires (run (alter i v) 9)

private theorem activeOf (a : Pace.Active x) (k : Nat) (l : 2≤k) :
    Pace.Active (x ^^^ 2^k) := by
  have r : (x ^^^ 2^k).testBit 0=true := by
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]
    exact a.2
  refine ⟨⟨?_,fun h => Bool.noConfusion (h.symm.trans r)⟩,r⟩
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false,r]
  exact a.1.1.trans a.2

theorem restored (h : Ready x) (d : transferOf false x=true)
    (i : Int) (l : 3≤i) (r : i≤5) :
    (∃ y, Pace.Active y ∧ alter i (row x)=row y) ∧ Short (alter i (row x)) := by
  obtain ⟨k,rfl,lo,hi⟩ : ∃ k : Nat, i=1+↑k ∧ 2≤k ∧ k≤4 :=
    ⟨(i-1).toNat,by omega,by omega,by omega⟩
  have p := pair h d
  have a := activeOf ⟨h,p.1⟩ k lo
  rw [alter_row]
  refine ⟨⟨_,a,rfl⟩,short a ?_⟩
  obtain ⟨_,_,b,c,e⟩ := p
  have : k=2 ∨ k=3 ∨ k=4 := by omega
  rw [mark,a.2,operand,Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_xor,b,c,e]
  rcases this with rfl|rfl|rfl <;> decide

theorem fresh (a : Pace.Active x) (m : mark x=false)
    (d : transferOf false (Quick.next x)=true) : Fresh (row x) (run (row x) 8) := by
  rw [a.1.pass]
  constructor
  · obtain ⟨_,_,b,c,e⟩ := pair a.1.next d
    by_cases p : x.testBit 2=(Quick.next x).testBit 2
    · by_cases q : x.testBit 3=(Quick.next x).testBit 3
      · refine ⟨5,by decide,by decide,?_⟩
        change x.testBit 4≠(Quick.next x).testBit 4
        intro z
        rw [mark,a.2,operand,p,q,z,b,c,e] at m
        contradiction
      exact ⟨4,by decide,by decide,q⟩
    exact ⟨3,by decide,by decide,p⟩
  intro i l r neq
  obtain ⟨p,q⟩ := restored a.1.next d i l r
  refine ⟨?_,p,q,q.fast⟩
  rw [alter,if_pos rfl]
  cases f : row x i <;> cases g : row (Quick.next x) i <;> simp_all

end Rule30.Quick.LampLoop
