import Rule30.Quad.CommandPairLoad

/-!
Five later data selections on the same evolving register. The
second through fifth read the two original operands in alternating
order, with indicated complements.
-/
namespace Rule30.Quad.Command.Pair
open Compact (Suffix)

variable {x : Row} {p q : Bool} {a : Nat} {V : Program}

def Aligned (V : Program) (s : List Op) :=
  ∀ i, ∀ hi : i<s.length, (current V i).op=s[i]

theorem bits {s : List Op} (h : Input x V.wire p) (w : Suffix x 1 a)
    (e : Aligned V s) (i : Nat) (lt : i<s.length) :
    (digits a s).testBit i=data x i := by
  induction s generalizing a V x p i with
  | nil => simp at lt
  | cons o s ih =>
    have g : V.op=o := e 0 (by simp)
    have l : Aligned V.rotate s := by
      intro j hj
      rw [←Recall.later]
      exact e (j+1) (by simp [hj])
    rw [digitStep]
    cases i with
    | zero =>
      change ((a.testBit 6).toNat+2*digits (fast o a) s).testBit 0=x 7
      rw [Nat.testBit_to_div_mod,←show a.testBit 6=x 7 from w 6]
      cases a.testBit 6 <;> simp
    | succ i =>
      have z := (instruction h).2
      rw [V.begin] at h
      have u := h.fast w
      rw [g] at u
      have y := ih z u l i (by simpa using lt)
      rw [Nat.testBit_succ,show ((a.testBit 6).toNat+2*digits (fast o a) s)/2=
        digits (fast o a) s by cases a.testBit 6 <;> simp <;> omega,y]
      rw [data,data,←run_add,Nat.succ_mul,Nat.add_comm 272]

def Reads (x : Row) (p q : Bool) :=
  (∀ i<18, data x i=true) ∧ data x 18=nand p q ∧ data x 32=(!p) ∧
  data x 47=q ∧ data x 62=p ∧ data x 64=(!q)

private theorem marks : ∀ p q,
    (∀ i : Fin 18, mask.testBit i.val=true ∧ (sample p q).testBit i.val=true) ∧
    (mask.testBit 18=true ∧ (sample p q).testBit 18=nand p q) ∧
    (mask.testBit 32=true ∧ (sample p q).testBit 32=(!p)) ∧
    (mask.testBit 47=true ∧ (sample p q).testBit 47=q) ∧
    (mask.testBit 62=true ∧ (sample p q).testBit 62=p) ∧
    (mask.testBit 64=true ∧ (sample p q).testBit 64=(!q)) := by decide +kernel

theorem measurements (m : Mode) (p q : Bool) : Reads (row m p q) p q := by
  have h : Aligned R ops := by
    intro i hi
    have z := layout ⟨i,by rw [length] at hi;omega⟩
    exact z
  have k (i : Nat) (b : Bool) (lt : i<67)
      (v : mask.testBit i=true ∧ (sample p q).testBit i=b) : data (row m p q) i=b := by
    have e := congrArg (fun w : Nat => w.testBit i) (checked m p q).2.2.2
    have r := ready m p q
    simp only [Nat.testBit_and,v.1,v.2,Bool.and_true,bits r.1 r.2 h i
      (by rw [length];exact lt)] at e
    exact e
  obtain ⟨w,b,c,d,e,f⟩ := marks p q
  exact ⟨fun i hi => k _ _ (by omega) (w ⟨i,hi⟩),k _ _ (by decide) b,
    k _ _ (by decide) c,k _ _ (by decide) d,k _ _ (by decide) e,k _ _ (by decide) f⟩

end Rule30.Quad.Command.Pair
