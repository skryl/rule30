import Rule30.RecurrentTwinTrace

/-!
Joint recovery of arbitrary earlier operands and gate values at
the sparse checkpoints. A diagnostic change of a gate output is
retained in the later readouts, separately from both operands.
-/
namespace Rule30.Recurrent.Twin
open Couple (Pair both quiet route)

def limit (i : Nat) := -54-base sparse i
def Same (x y : Row) (i : Nat) := ∀ j ≥ limit i, x j = y j

theorem bounds (i : Nat) :
    limit i ≤ lamp sparse i ∧ limit i ≤ cell sparse i ∧
    cell sparse i < low sparse i ∧ low sparse i < high sparse i ∧ high sparse i < 864 := by
  unfold limit lamp cell low high report snd base
  cases route i <;> simp <;> omega

theorem distant {i j : Nat} (h : i < j) : high sparse j < limit i := by
  have a := Couple.apart h
  have b : snd (route j) ≤ 4 := by cases route j <;> decide
  unfold high limit base
  change 19*(sparse.epoch i:Int)+2400 < 19*(sparse.epoch j:Int) at a
  omega

theorem lower {i j : Nat} (h : i ≤ j) : limit j ≤ limit i := by
  have a := Couple.distance h
  change sparse.epoch i ≤ sparse.epoch j at a
  unfold limit base
  omega

theorem outside (z : Row) (i : Nat) (e : Pair) (j : Int) (hi : high sparse i < j) :
    change sparse z i e j = z j := by
  have := bounds i
  obtain ⟨a,b⟩ := e
  cases a <;> cases b <;> simp [change,Dual.mark,toggle,show j ≠ high sparse i by omega,
    show j ≠ low sparse i by omega]

theorem no_change (z : Row) (i : Nat) (r : Bool) (j : Int) (hi : cell sparse i < j) :
    drive sparse z i r j = Ruler.frame z (delay sparse i) j := by
  rw [← quiet_drive]
  unfold drive
  apply Ruler.same (a:=j) _ _ _ (Int.le_refl _)
  intro k hk
  cases r
  · rfl
  · exact if_neg (show k ≠ cell sparse i by omega)

theorem preserves {x : Row} (b : Line.Blank x) (n : Nat) (j : Int) (lo : limit n ≤ j) :
    Ruler.frame x (delay sparse n) j = x j := by
  rw [sparse_delay,Couple.delay]
  change -54-19*(34+(Couple.turns n:Int)) ≤ j at lo
  exact Reread.fixed b _ _ _ (by omega)

variable {x y : Row} {i n : Nat}

theorem Same.earlier (a : Same x y n) (h : i ≤ n) : Same x y i :=
  fun j lo => a j (Int.le_trans (lower h) lo)

theorem Same.record (a : Same x y i) : Twin.record sparse x i = Twin.record sparse y i := by
  have := bounds i
  rw [actual,actual,a _ (by omega),a _ (by omega)]

theorem Same.read (a : Same x y i) : readout sparse x i = readout sparse y i :=
  Ruler.same a _ _ (bounds i).2.1

theorem Same.report (a : Same x y i) :
    Ruler.frame x 37 (lamp sparse i) = Ruler.frame y 37 (lamp sparse i) :=
  Ruler.same a _ _ (bounds i).1

theorem clear (cs : List Pair) (a b : Bool) (h : Edits) (i : Nat) :
    Line.Blank (test sparse cs a b h i) := by
  induction i with
  | zero =>
    intro j hi
    have := bounds 0
    rw [test,outside _ _ _ _ (by omega),before]
    exact blank _ _ _ _ _ _ hi
  | succ i ih =>
    intro j hi
    have := bounds i
    have := bounds (i+1)
    rw [test,outside _ _ _ _ (by omega),before,no_change _ _ _ _ (by omega)]
    exact ih.future _ _ hi

theorem old_region (cs : List Pair) (a b : Bool) (h : Edits) (lt : i < n) :
    Same (test sparse cs a b h (n+1)) (test sparse cs a b h n) i := by
  have u := distant lt
  have v := distant (by omega : i < n+1)
  have := bounds n
  have := lower (by omega : i ≤ n)
  intro j lo
  rw [test,outside _ _ _ _ (by omega),before,no_change _ _ _ _ (by omega)]
  exact preserves (clear cs a b h n) _ _ (by omega)

theorem last_region (cs : List Pair) (a b : Bool) (h : Edits) (i : Nat) :
    Same (test sparse cs a b h (i+1)) (drive sparse (test sparse cs a b h i) i (h.result i)) i := by
  have u := distant (by omega : i < i+1)
  intro j lo
  rw [test,outside _ _ _ _ (by omega),before]
  rfl

theorem direct (z : Row) (i : Nat) (r : Bool) (b : Line.Blank z) :
    record sparse (drive sparse z i r) i = record sparse z i := by
  have := bounds i
  rw [actual,actual,no_change _ _ _ _ (by omega),no_change _ _ _ _ (by omega),
    preserves b _ _ (by omega),preserves b _ _ (by omega)]

def raised (z : Row) (i : Nat) (r : Bool) :=
  Dual.mark (Ruler.frame z (65-stage (route i))) (cell sparse i) r

theorem later (z : Row) (i : Nat) (r : Bool) (b : Line.Blank z) :
    Same (Ruler.frame (drive sparse z i r) (65-stage (route i))) (raised z i r) i := by
  have h : Line.Blank (raised z i r) := by
    intro j hi
    have := bounds i
    cases r
    · exact b.future _ _ hi
    · change (if j = cell sparse i then _ else _) = _
      rw [if_neg (show j ≠ cell sparse i by omega)]
      exact b.future _ _ hi
  intro j lo
  have := enough sparse i
  change Ruler.frame (Ruler.frame (raised z i r) (delay sparse i-(65-stage (route i)))) _ j = _
  rw [← Ruler.add,Nat.sub_add_cancel (by omega)]
  exact preserves h i j lo

theorem revised (z : Row) (i : Nat) (r : Bool) (b : Line.Blank z) :
    readout sparse (drive sparse z i r) i = (readout sparse z i ^^ r) := by
  unfold readout
  rw [later z i r b _ (bounds i).2.1]
  cases r <;> simp [raised,Dual.mark,toggle]

theorem displayed (z y : Row) (i : Nat) (r : Bool) (b : Line.Blank z)
    (a : Live (zoom sparse z i) y (route i)) :
    Ruler.frame (drive sparse z i r) 37 (lamp sparse i) = readout sparse (drive sparse z i r) i := by
  have eq : gateRow (zoom sparse z i) (route i) r = zoom sparse (raised z i r) i := by
    funext j
    unfold gateRow zoom raised
    cases r <;> simp [Dual.mark,toggle,cell,Line.translated_right]
  have h := a.echo r
  rw [eq] at h
  unfold zoom at h
  rw [Line.translated_right] at h
  have u := later z i r b
  have := lengths (route i)
  rw [show (37:Nat)=(65-stage (route i))+(37-(65-stage (route i))) by omega,Ruler.add,
    Ruler.same u _ _ (bounds i).1,readout,u _ (bounds i).2.1]
  exact h

end Rule30.Recurrent.Twin
