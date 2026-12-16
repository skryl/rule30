import Rule30.TagRelayApexBraidKeep

/-! Variable return times under a sequence of diagnostic edits.
A true mask bit clears the high at 179 on that visit. A false
bit makes no edit. The underlying keys and initial row are fixed.
The next head at 174 carries the previous physical decision. -/
namespace Rule30.TagRelay.Apex.Braid.Keep

def age (b : Bool) := if b then 352072 else 176036
def gap (b : Bool) := if b then 264054 else 88018
def land (x : Row) (flip : Bool) := if flip then resume x 7 else run x 88018
def port (x : Row) := run x 51994 174

variable {x : Row} {b : Bool}

theorem returned (g : Prepared x (next b)) : Prepared (run x (gap b)) (root b) := by
  cases b
  · exact periodic g
  have h := periodic (periodic (periodic g))
  rw [←run_add,←run_add] at h
  exact h

def decision (x : Row) (flip : Bool) := port x ^^ flip
def nextRow (x : Row) (flip : Bool) := run (land x flip) (gap (decision x flip))

theorem retained (g : Prepared x (root b)) (flip : Bool) :
    port x=b ∧ Prepared (land x flip) (next (decision x flip)) ∧
      Prepared (nextRow x flip) (root (decision x flip)) ∧
      port (nextRow x flip)=decision x flip := by
  have e : port x=b := (same_suffix g).2.1
  have a : Prepared (land x flip) (next (decision x flip)) := by
    rw [decision,e]
    cases flip
    · simp only [Bool.xor_false]
      exact (same_suffix g).2.2.2.2
    simp only [Bool.xor_true]
    exact (reversed g).2
  exact ⟨e,a,returned a,(same_suffix (returned a)).2.1⟩

theorem unedited (g : Prepared x (root b)) : nextRow x false=run x (age b) := by
  have e : port x=b := (same_suffix g).2.1
  rw [nextRow,land,if_neg (by decide),decision,e,Bool.xor_false,←run_add]
  cases b <;> rfl

abbrev Mask := Nat → Bool
def bit (m : Mask) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => bit m b n ^^ m n
def state (m : Mask) (x : Row) : Nat → Row
  | 0 => x
  | n+1 => nextRow (state m x n) (m n)
def time (m : Mask) (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => time m x n+age (decision (state m x n) (m n))

theorem recurring (g : Prepared x (root b)) (m : Mask) (n : Nat) :
    Prepared (state m x n) (root (bit m b n)) ∧ port (state m x n)=bit m b n := by
  induction n with
  | zero => exact ⟨g,(same_suffix g).2.1⟩
  | succ n ih =>
    have h := retained ih.1 (m n)
    rw [state,bit,←ih.2]
    exact h.2.2

theorem timing (g : Prepared x (root b)) (m : Mask) (n : Nat) :
    time m x (n+1)=time m x n+age (bit m b (n+1)) := by
  rw [time,decision,(recurring g m n).2,bit]

theorem ordinary (g : Prepared x (root b)) (n : Nat) :
    Prepared (run x (age b*n)) (root b) ∧ port (run x (age b*n))=b := by
  induction n with
  | zero => exact ⟨g,(same_suffix g).2.1⟩
  | succ n ih =>
    have h := (retained ih.1 false).2.2
    rw [unedited ih.1,decision,ih.2,Bool.xor_false] at h
    rw [Nat.mul_succ,run_add]
    exact h

end Rule30.TagRelay.Apex.Braid.Keep
