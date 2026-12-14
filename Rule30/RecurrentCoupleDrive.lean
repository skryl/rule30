import Rule30.RecurrentCoupleLoaded

/-!
An intervention at the nonlinear gate. One single change after
the pair is written changes both cells of every subsequent pair.
All earlier pairs, including the operands, are retained.
-/
namespace Rule30.Recurrent.Couple

def drive (x : Row) (n : Nat) (r : Bool) :=
  let t := 24-stage (route n)
  Ruler.frame (Dual.mark (Ruler.frame x t) (early n) r) (delay n-t)

theorem enough (n : Nat) : 24 ≤ delay n := by
  have := (sparse.good n).1
  have := duration (route n)
  rw [arrival_time]
  omega

theorem ordinary_drive (x : Row) (n : Nat) : drive x n false = wait x n := by
  have := enough n
  change Ruler.frame (Ruler.frame x (24-stage (route n))) _ = _
  rw [← Ruler.add,Nat.add_sub_of_le (by omega)]
  rfl

theorem moved (x : Row) (n : Nat) (r : Bool) :
    localRow (drive x n r) (n+1) =
      advanceContact (localRow x n) (route n) r (sparse.gap n) := by
  have d := duration (route n)
  have := (sparse.good n).1
  have a : sentRow (localRow x n) (route n) r =
      fun j => Dual.mark (Ruler.frame x (24-stage (route n))) (early n) r
        (j-base sparse n) := by
    funext j
    unfold sentRow localRow zoom
    cases r <;> simp [Dual.mark,toggle,early,Line.translated_right]
  funext i
  rw [advanceContact,a,Line.translated_right]
  unfold localRow zoom drive
  rw [show delay n-(24-stage (route n))=13*sparse.gap n-24+stage (!(route n)) by
       rw [arrival_time];omega]
  congr 1
  rw [base,base,sparse.add]
  omega

variable {x : Row} {n : Nat}

theorem forward (a : Shield (localRow x n) (route n)) (r : Bool) :
    Shield (localRow (drive x n r) (n+1)) (route (n+1)) ∧
    record (drive x n r) (n+1) = source (law (record x n) ^^ r) := by
  have u := a.next r (sparse.good n)
  rw [← moved,← route] at u
  exact ⟨u.1.shield,u.2⟩

theorem advances (a : Shield (localRow x n) (route n)) (k : Nat) :
    Shield (localRow (advanceMany x n k) (n+k)) (route (n+k)) ∧
    record (advanceMany x n k) (n+k) = state (record x n) k := by
  induction k with
  | zero => exact ⟨a,rfl⟩
  | succ k ih =>
    have u := forward ih.1 false
    rw [ordinary_drive,ih.2,Bool.xor_false] at u
    exact u

theorem stable (a : Line.Blank x) (n k i : Nat) (le : i ≤ n) :
    record (advanceMany x n k) i = record x i := by
  have b (r : Nat) : Line.Blank (advanceMany x n r) := by
    induction r with
    | zero => exact a
    | succ r ih => exact ih.future _
  induction k with
  | zero => rfl
  | succ k ih =>
    have := distance (by omega : i ≤ n+k)
    have h : Near (localRow (advanceMany x n (k+1)) i) (localRow (advanceMany x n k) i) := by
      intro j lo _
      change Ruler.frame (advanceMany x n k) (_*Append.period (turns (n+k)))
        (j-19*(turns i:Int)) = _
      exact Reread.fixed (b k) _ _ _ (by omega)
    exact (h.stored _).trans ih

theorem no_change (x : Row) (n : Nat) (r : Bool) (i : Int) (hi : early n < i) :
    drive x n r i = wait x n i := by
  rw [← ordinary_drive]
  unfold drive
  apply Ruler.same (a:=i) _ _ _ (Int.le_refl _)
  intro k hk
  cases r
  · rfl
  · exact if_neg (by omega : k ≠ early n)

theorem clear (a : Line.Blank x) (n : Nat) (r : Bool) :
    Line.Blank (drive x n r) := by
  intro i hi
  rw [no_change _ _ _ _ (by unfold early base;omega)]
  exact a.future _ _ hi

theorem old (a : Archive x n) (r : Bool) (k i : Nat) (le : i ≤ n) :
    record (advanceMany (drive x n r) (n+1) k) i = record x i := by
  have := slot_bounds (route i)
  have d : base sparse i ≤ base sparse n := by
    have := distance le
    change 19*(turns i:Int) ≤ 19*(turns n:Int)
    omega
  have hi : early n < location i := by unfold location early;omega
  rw [stable (clear a.blank _ _) _ _ _ (by omega),← a.keep i le,
    address,address,no_change _ _ _ _ hi,no_change _ _ _ _ (by omega)]

theorem coupled (x r : Bool) (k : Nat) :
    state (source (x ^^ r)) k = both (state (source x) k) (r,r) := by
  induction k generalizing x with
  | zero => cases x <;> cases r <;> rfl
  | succ k ih =>
    have step (p : Pair) : state p (k+1) = state (source (law p)) k := by
      clear ih
      induction k with
      | zero => rfl
      | succ t it => rw [state,it,← state]
    rw [step,step (source x),show law (source (x ^^ r)) = (law (source x) ^^ r)
        by cases x <;> cases r <;> rfl,ih]

theorem footprint (a : Archive x n) (r : Bool) (k i : Nat) (le : i ≤ k) :
    record (advanceMany (drive x n r) (n+1) k) (n+1+i) =
      both (record (advanceMany (wait x n) (n+1) k) (n+1+i)) (r,r) := by
  have aux (q : Bool) :
      record (advanceMany (drive x n q) (n+1) k) (n+1+i) =
      state (source (law (record x n) ^^ q)) i := by
    have h := forward a.active q
    have b (t : Nat) : Line.Blank (advanceMany (drive x n q) (n+1) t) := by
      induction t with
      | zero => exact clear a.blank _ _
      | succ t ih => exact ih.future _
    obtain ⟨t,eq⟩ : ∃ t, k=i+t := ⟨k-i,by omega⟩
    rw [eq,nested,stable (b i) _ _ _ (Nat.le_refl _),(advances h.1 i).2,h.2]
  rw [aux,← ordinary_drive x n,aux,Bool.xor_false,coupled]

end Rule30.Recurrent.Couple
