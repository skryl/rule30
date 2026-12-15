import Rule30.Odometer

/-!
Give each candidate time a finite label. Number the occurrences
of each label separately. With enough candidates one label supplies
the whole timetable, including the initial read.
-/
namespace Rule30.Transit.Spool

def count (f : Nat → Nat) (r n : Nat) :=
  ((List.range n).filter (fun i => f i==r)).length

def choose (f : Nat → Nat) (d m n : Nat) :=
  Odometer.first (fun r => decide (n<count f r m)) d

def atRank (f : Nat → Nat) (r m q : Nat) :=
  Odometer.first (fun i => decide (f i=r ∧ count f r i=q)) m

variable {f g : Nat → Nat} {d m n i j r q : Nat}

theorem count.zero (f : Nat → Nat) (r : Nat) : count f r 0=0 := rfl

theorem count.next (f : Nat → Nat) (r n : Nat) :
    count f r (n+1)=count f r n+if f n=r then 1 else 0 := by
  simp [count,List.range_succ,List.filter_append,List.filter_cons]
  split <;> simp

theorem count.mono (f : Nat → Nat) (r : Nat) (l : i≤j) :
    count f r i≤count f r j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [count.next]; omega

theorem count.same (r : Nat) (e : ∀ i<n, f i=g i) :
    count f r n=count g r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count.next,count.next,ih (fun i l => e i (by omega)),e n (by omega)]

private theorem partition (l : List Nat) (f : Nat → Nat) (r : Nat) :
    (l.filter (fun i => decide (f i<r+1))).length=
      (l.filter (fun i => decide (f i<r))).length+
      (l.filter (fun i => f i==r)).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.filter_cons,beq_iff_eq]
    split <;> split <;> split <;> simp_all <;> omega

theorem supplied (h : ∀ i<m, f i<d) (b : d*n<m) :
    n<count f (choose f d m n) m := by
  apply Classical.byContradiction
  intro low
  have t := Odometer.first_spec (fun r => decide (n<count f r m)) d
  have e : choose f d m n=d := t.2.2 (decide_eq_false low)
  have upper (r : Nat) (l : r≤d) :
      ((List.range m).filter (fun i => decide (f i<r))).length≤r*n := by
    induction r with
    | zero => simp
    | succ r ih =>
      have u := ih (by omega)
      have a : decide (n<count f r m)=false := t.2.1 r (by rw [←e] at l; exact l)
      have v : count f r m≤n := Nat.le_of_not_gt (of_decide_eq_false a)
      rw [partition,Nat.succ_mul]
      exact Nat.add_le_add u v
  have all : (List.range m).filter (fun i => decide (f i<d))=List.range m := by
    apply List.filter_eq_self.mpr
    exact fun i l => decide_eq_true (h i (List.mem_range.mp l))
  have bad := upper d (Nat.le_refl _)
  rw [all,List.length_range] at bad
  omega

private theorem witness (l : q<count f r m) :
    ∃ i<m, f i=r ∧ count f r i=q := by
  induction m with
  | zero => rw [count.zero] at l;omega
  | succ m ih =>
    by_cases h : q<count f r m
    · obtain ⟨i,a,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    rw [count.next] at l
    split at l
    · exact ⟨m,by omega,by assumption,by omega⟩
    omega

theorem ranked (l : q<count f r m) :
    atRank f r m q<m ∧ f (atRank f r m q)=r ∧ count f r (atRank f r m q)=q := by
  have t := Odometer.first_spec (fun i => decide (f i=r ∧ count f r i=q)) m
  obtain ⟨i,a,e⟩ := witness l
  have b : atRank f r m q≤i := Nat.le_of_not_gt fun h =>
    Bool.false_ne_true ((t.2.1 i h).symm.trans (decide_eq_true e))
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction
  intro g
  have k : atRank f r m q=m := t.2.2 (decide_eq_false g)
  omega

theorem ordered (h : i<j) (l : j<count f r m) :
    atRank f r m i<atRank f r m j := by
  have a := (ranked (Nat.lt_trans h l)).2.2
  have b := (ranked l).2.2
  apply Nat.lt_of_not_ge
  intro u
  have := count.mono f r u
  omega

end Rule30.Transit.Spool
