import Rule30.QuickLibraryPace

/-!
Every operand pair in the parity program contains two opposite
literals. The score counts odd-parity prefixes. Even for equal-length
inputs and public geometry, any one-pass split after the first half
requires unboundedly many intermediate states.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace

def toggle (b : Bool) : Record := (b,!b)

def parity (a : Bool) : List Bool → List Bool
  | [] => []
  | b::w => (a ^^ b)::parity (a ^^ b) w

def weight : List Bool → Nat
  | [] => 0
  | b::w => b.toNat+weight w

theorem toggled (a b : Bool) : select a (toggle b)=(a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem parity_score (a : Bool) (w : List Bool) :
    score a (w.map toggle)=weight (parity a w) := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => rw [List.map_cons,score,toggled,parity,weight,ih]

theorem parity_threshold (w : List Bool) {c : Nat} (h : c≤w.length) :
    (∃ t, marker.fires (run (machine.row (encode false (w.map toggle) c)) t)) ↔
      c≤weight (parity false w) := by
  rw [←parity_score]
  exact (complete false _ (c:=c) (by simpa)).1

/-- Differences produce any desired sequence of running parities.
This is a witness generator for the lower bound, separate from the encoder. -/
def differences (a : Bool) : List Bool → List Bool
  | [] => []
  | b::w => (a ^^ b)::differences b w

theorem differences_length (a : Bool) (w : List Bool) :
    (differences a w).length=w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => rw [differences,List.length_cons,List.length_cons,ih]

theorem undo (a : Bool) (w : List Bool) : parity a (differences a w)=w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [differences,parity,show (a ^^ (a ^^ b))=b by cases a <;> cases b <;> rfl,ih]

theorem reset (a : Bool) (w v : List Bool) :
    weight (parity a (differences a (w++[false])++v)) =
      weight w+weight (parity false v) := by
  induction w generalizing a with
  | nil =>
    rw [List.nil_append,differences,differences,List.cons_append,List.nil_append,parity,
      show (a ^^ (a ^^ false))=false by cases a <;> rfl,weight,weight]
    rfl
  | cons b w ih =>
    rw [List.cons_append,differences,List.cons_append,parity,
      show (a ^^ (a ^^ b))=b by cases a <;> cases b <;> rfl,weight,ih,weight,Nat.add_assoc]

def blockBits (m n : Nat) := List.replicate m true ++ List.replicate n false

theorem block_weight (m n : Nat) : weight (blockBits m n)=m := by
  induction m with
  | zero =>
    simp only [blockBits,List.replicate_zero,List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,weight,ih]
      rfl
  | succ m ih =>
    rw [blockBits,List.replicate_succ,List.cons_append,weight]
    change 1+weight (blockBits m n)=m+1
    rw [ih,Nat.add_comm]

variable {n : Nat}

def left (i : Fin (n+1)) :=
  differences false (blockBits i.val (n-i.val) ++ [false])

def right (j : Fin (n+1)) :=
  differences false (blockBits (n+1-j.val) j.val)

theorem halves (i j : Fin (n+1)) : (left i).length=n+1 ∧ (right j).length=n+1 := by
  simp only [left,right,differences_length,blockBits,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

theorem strict (i j : Fin (n+1)) :
    (∃ t, marker.fires (run
      (machine.row (encode false ((left i++right j).map toggle) (n+2))) t)) ↔ j.val<i.val := by
  obtain ⟨l,r⟩ := halves i j
  rw [parity_threshold _ (by rw [List.length_append,l,r];omega),left,reset,right,undo,
    block_weight,block_weight]
  omega

/-- Any computation summarizing the first half before consuming the
second half must distinguish all n+1 prefixes. Its rules may depend on n. -/
theorem distinguish {State : Type} (state : Fin (n+1) → State)
    (accept : State → Fin (n+1) → Prop)
    (ok : ∀ i j, accept (state i) j ↔ ∃ t, marker.fires (run
      (machine.row (encode false ((left i++right j).map toggle) (n+2))) t)) :
    ∀ i j, state i=state j → i=j := by
  intro i j eq
  have test (u v : Fin (n+1)) : accept (state u) v ↔ v.val<u.val := (ok u v).trans (strict u v)
  have a := test i i
  have b := test i j
  rw [eq,test] at a b
  exact Fin.ext (by omega)

end Rule30.Quick.Seven.Library.Braid.Pace
