import Rule30.RecurrentAppendWord

/-!
A single raw input site controls the polarity of the entire tape,
including all newly allocated pairs. No edit to an intermediate row
is needed for this comparison. The remaining input cells, preloads,
program and clock are identical.
-/
namespace Rule30.Recurrent.Append

def rev (x : Pair) (e : Bool) := (x.1 ^^ e,x.2 ^^ e)

theorem common (ps : List Dual.Command) :
    ∃ k : Nat, ∀ a b,
      (∀ i : Int, i < -12238*(k:Int) → seed ps a b i = ground i) ∧
      (∀ i : Int, i ≥ 256 → seed ps a b i = false) ∧
      seed ps a b 21 = a ∧ seed ps a b 32 = b := by
  obtain ⟨k,h⟩ := Dual.left (delays ps.length) ps
  exact ⟨k,fun a b => ⟨h a b,Dual.right _ _ _ _,Dual.raw _ _ _ _⟩⟩

theorem single (ps : List Dual.Command) (j : Int) :
    seed ps false true j ≠ seed ps true true j ↔ j = 21 := by
  have u := Dual.raw (delays ps.length) ps false true
  have v := Dual.raw (delays ps.length) ps true true
  unfold seed
  by_cases a : j=21
  · subst j;rw [u.1,v.1];decide
  by_cases b : j=32
  · subst j;rw [u.2,v.2];decide
  rw [Dual.apart _ _ false true _ a b,Dual.apart _ _ true true _ a b]
  simp [a]

theorem gate_flip (ps : List Dual.Command) (a b : Bool) (i : Nat) :
    Dual.control a b ps i = (Dual.control true true ps i ^^ !(a && b)) := by
  induction i with
  | zero => simp [Dual.control]
  | succ i ih => rw [Dual.control,Dual.control,ih,Dual.cast]

theorem pair_flip (p : Dual.Command) (g e : Bool) :
    Dual.write2 p (g ^^ e) = rev (Dual.write2 p g) e := by
  obtain ⟨a,b,c⟩ := p
  decide +revert +kernel

theorem late_flip (g e w : Bool) :
    result w (carries (g ^^ e) w) = rev (result w (carries g w)) e := by
  decide +revert +kernel

theorem all (ps : List Dual.Command) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    pair (panel ps a b n) ps.length i =
      rev (pair (panel ps true true n) ps.length i) (!(a && b)) := by
  rcases Nat.lt_or_ge i ps.length with lt|ge
  · have u := List.getElem?_eq_getElem lt
    rw [contents _ _ _ _ _ le u,contents _ _ _ _ _ le u,gate_flip,pair_flip]
  · have k : kind ps.length i = .add (decide ((i-ps.length)%2=1)) := if_neg (by omega)
    rw [appended _ _ _ _ _ le k,appended _ _ _ _ _ le k,word,gate_flip,late_flip]
    rfl

theorem every (ps : List Dual.Command) (n i : Nat) (le : i ≤ n) (v : Bool) :
    panel ps false true n (address ps.length i v) =
      !(panel ps true true n (address ps.length i v)) := by
  have h := all ps false true n i le
  simp only [pair,rev,Bool.false_and,Bool.not_false,Bool.xor_true,Prod.mk.injEq] at h
  cases v
  · exact h.1
  · exact h.2

end Rule30.Recurrent.Append
