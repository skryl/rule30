import Rule30.CompassBellApertureSevenWellRoute

/-!
A ticket occupies logical digit 73 of the freshly computed
word. The command enters through a 75-position extension.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (binary Digit Line bit tag)

def raw (t : Time) (x i : Nat) := binary (x.testBit i) (decide (i=73) && !reload t)

def writeCell (t : Time) (x i : Nat) : Tape :=
  if i=73 ∧ probe t then marked (x.testBit i) else [datum (t+1) (raw t x i)]

def edit (t : Time) (e : Bool) (x : Nat) := if probe t && e then x ^^^ 2^73 else x

def report (t : Time) (e : Bool) (x n : Nat) : Event :=
  if 73<n ∧ probe t then some (x.testBit 73,e) else none

theorem unchanged (t : Time) (e : Bool) (x i : Nat) (h : ¬(i=73 ∧ probe t)) :
    raw t x i=raw t (edit t e x) i := by
  unfold raw edit
  split
  · rename_i b
    have v := (Bool.and_eq_true_iff.mp b).1
    have p : 73≠i := fun l => h ⟨l.symm,v⟩
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    simp [p,Ne.symm p]
  rfl

theorem probeTime {t : Time} (h : probe t) : t=27 := by
  exact Fin.ext (of_decide_eq_true h)

theorem wrote (σ : Scheme) (t : Time) (x : Nat) (e : Bool) (n : Nat) :
    Via σ (report t e x n) 1 (parts n (writeCell t x)) 1
      (cells n (fun i => copyTo (t+1) (raw t (edit t e x) i))) := by
  induction n with
  | zero => exact via ((scanner σ).empty 1)
  | succ n ih =>
    rw [more,longer,writeCell]
    by_cases h : n=73 ∧ probe t
    · obtain ⟨rfl,z⟩ := h
      have f := probeTime z
      subst t
      have l : raw 27 (edit 27 e x) 73=binary (x.testBit 73 ^^ e) true := by
        cases e
        · rw [Bool.xor_false];rfl
        rw [raw,edit,if_pos (by decide),Nat.testBit_xor,Nat.testBit_two_pow];rfl
      rw [if_pos ⟨rfl,z⟩,l]
      exact (issue σ _ _).pre ih
    have p : report t e x (n+1)=report t e x n := by
      unfold report
      by_cases q : probe t
      · have k : n≠73 := fun v => h ⟨v,q⟩
        simp [q,show 73<n+1 ↔ 73<n by omega]
      simp [q]
    rw [if_neg h,p,unchanged t e x n h]
    exact ih.post (constant _ _ _)

def info (x i : Nat) := binary (x.testBit i) (decide (i=73))
def words (t : Time) (n x : Nat) := cells n (fun i => copyTo t (info x i))

theorem low (g : Twist.Command) {j : Nat} (l : j<75) (x : Nat) :
    (pack g 0).testBit j=(pack g x).testBit j := by
  have u : ∀ k y z : Nat, y%2^k=z%2^k → (extend y)%2^(k+15)=(extend z)%2^(k+15) := by
    intro k y z h
    rw [extend,extend,Motion.combine (show y%2^k=y%2^k from rfl),Motion.combine h.symm]
  have z : ∀ y,Motion.prepend 30 (Twist.glyph g) y%2^30=Twist.glyph g%2^30 :=
    fun y => by rw [Motion.prepend,Nat.add_mul_mod_self_left,Nat.mod_mod]
  exact (Match.same (u 60 _ _ (u 45 _ _ (u 30 _ _ ((z 0).trans (z x).symm)))) j l).trans
    (initial (pack g x) 75 j l).symm

theorem high (g : Twist.Command) (x j : Nat) :
    (pack g x).testBit (75+j)=x.testBit j := by
  rw [pack,train,train,train,train,show 75+j=15+(15+(15+(30+j))) by omega]
  iterate 3 rw [←Nat.testBit_shiftRight,extend,Motion.trim]
  rw [←Nat.testBit_shiftRight,Motion.trim]

theorem literalsVia (σ : Scheme) (t : Time) (g : Twist.Command) :
    Via σ none 1 (literals t g) 1 (words t 75 (pack g 0)) := by
  have h := strand σ t 75 (info (pack g 0))
  have e (n : Nat) (a : Nat → Token) : (List.range n).map a=cells n a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [longer,List.range_succ,List.map_append,ih];rfl
  rw [literals,e]
  exact h

end Rule30.Watched.Control.Seven.Edge.Well
