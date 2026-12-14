import Rule30.RecurrentStamp

/-!
Any finite binary word can be the simultaneous contents of the
selector archive. The instructions used for this construction are
only copy or invert. Hence every address really depends on every
preceding selector. One pulse changes exactly a suffix.
-/
namespace Rule30.Recurrent.Line

theorem stream_eq (qs : List Instruction) (n : Nat) : stream qs n = qs.drop n := by
  induction n with
  | zero => simp [stream]
  | succ n ih => rw [stream,ih,List.tail_drop]

def instruction (e : Bool) : Instruction := (e,!e)

def toggles (d : Nat → Bool) (m : Nat) : List Instruction :=
  List.ofFn (fun i : Fin m => instruction (d i.val))

theorem toggles_at (d : Nat → Bool) (m n : Nat) :
    letter (toggles d m) n = instruction (if n < m then d n else false) := by
  rw [letter,head,stream_eq,List.headD_eq_head?_getD,List.head?_drop,
    toggles,List.getElem?_ofFn]
  by_cases p : n < m
  · rw [dif_pos p,if_pos p]; rfl
  · rw [dif_neg p,if_neg p]; rfl

theorem advance_word (e g : Bool) : choose (instruction e) g = (g ^^ e) := by
  decide +revert +kernel

theorem all_change (d : Nat → Bool) (m i k : Nat) : change (toggles d m) i k = true := by
  have on (n : Nat) : follows (letter (toggles d m) n) = true := by
    rw [toggles_at]
    have h (b : Bool) : follows (instruction b) = true := by decide +revert +kernel
    exact h _
  induction k with
  | zero => rw [change,on]
  | succ k ih => rw [change,on,ih];rfl

theorem suffix (a b : Bool) (d : Nat → Bool) (m i n j : Nat) (le : i ≤ n) (old : j ≤ n) :
    struck (toggles d m) a b i n (address j) =
      (result a b (toggles d m) j ^^ decide (i ≤ j)) := by
  rcases Nat.lt_trichotomy i j with p|p|p
  · obtain ⟨k,eq⟩ : ∃ k : Nat, j = i+k+1 := ⟨j-i-1,by omega⟩
    subst j
    rw [after_hit _ _ _ _ _ _ old,all_change,decide_eq_true (by omega)]
  · subst j
    rw [at_hit _ _ _ _ _ le,decide_eq_true (by omega),Bool.xor_true]
  · rw [before_hit _ _ _ _ _ _ le p,decide_eq_false (by omega),Bool.xor_false]

/-- Only the first m+1 values of w are used. No write uses a
constant instruction. -/
def encode (w : Nat → Bool) (m : Nat) :=
  toggles (fun i => w i ^^ w (i+1)) m

theorem encoded (w : Nat → Bool) (m j : Nat) (le : j ≤ m) :
    result true (!w 0) (encode w m) j = w j := by
  induction j with
  | zero => simp [result]
  | succ j ih =>
    rw [result,ih (by omega),encode,toggles_at,if_pos (by omega),advance_word]
    simp

/-- The same finite seed works at every later checkpoint. -/
theorem any_word (w : Nat → Bool) (m n j : Nat) (late : m ≤ n) (old : j ≤ m) :
    run (board (encode w m) true (!w 0) n) 4 (address j+4) = w j := by
  rw [(board_outputs _ _ _ _ _ (by omega : j ≤ n)).1,encoded _ _ _ old]

theorem word_intervention (w : Nat → Bool) (m n i j : Nat)
    (late : m ≤ n) (whereGate : i ≤ m) (old : j ≤ m) :
    struck (encode w m) true (!w 0) i n (address j) = (w j ^^ decide (i ≤ j)) := by
  rw [← encoded w m j old]
  exact suffix _ _ _ _ _ _ _ (by omega) (by omega)

end Rule30.Recurrent.Line
