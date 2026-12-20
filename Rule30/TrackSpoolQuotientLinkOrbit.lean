import Rule30.TrackSpoolQuotientLinkStream

/-!
The register returns to its branch class on a full input. After a
missing group marker, the same suffix instead shifts the second
parity by one. This affects precisely the surviving groups.
-/
namespace Rule30.TrackSpool.Quotient.Link

def rotate (q : R) : S → R
  | 0 | 4 => q
  | 1 | 5 => shift true q
  | 2 | 6 => shift true (shift true q)
  | 3 | 7 => shift true (shift true (shift true q))

def other : R → R
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | q => q

theorem carry (x : Bool) (q : S) (w : Tape) :
    scan 3 (count 3 x q) w=count 3 x (scan 3 q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons y w ih =>
    rw [scan,scan,(by decide : ∀x y q,count 3 y (count 3 x q)=count 3 x (count 3 y q)),ih]

theorem full (q : R) (w : Tape) : walk q (strip w)=rotate q (scan 3 0 w) := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih =>
    rw [show strip (x::w)=row x ++ strip w by rfl,walk_append,(tick q x).1,ih,scan,carry]
    have e : ∀ (q : R) (x : Bool) (i : S), i.val≤3 →
        rotate (shift x q) i=rotate q (count 3 x i) := by decide +kernel
    exact e q x _ (balance (d:=3) (by decide) 0 w (Nat.zero_le _)).1

theorem closed (w : Tape) : walk (enter w) (strip w)=enter w := by
  rw [full,enter]
  exact (by decide +kernel : ∀i,rotate (mode i) i=mode i) _

theorem coupled (q : R) (v : List Cell) : walk (other q) v=other (walk q v) := by
  induction v generalizing q with
  | nil => rfl
  | cons c v ih =>
    have e : ∀k x q, (Cell.mk k x).move (other q)=other ((Cell.mk k x).move q) := by
      intro k;cases k <;> decide +kernel
    cases c
    rw [walk,walk,e,ih]

def paired (w : Tape) := w.count true%4=0

theorem normal (w : Tape) : enter w=0 ↔ paired w := by
  have g : ∀i,mode i=0 ↔ i.val=0 := by decide +kernel
  rw [enter,g,(measure (d:=3) (by decide) w).1]
  rfl

/-- A missing second dividend moves every subsequent two-marker
group boundary. At a surviving first marker exactly one of the two
runs emits the corresponding second marker. -/
theorem shifted : ∀ (q : R) (x : Bool),right q=true →
    right (shift x q)=true ∧
    (a (other q) (row x)).count true=(a q (row x)).count true ∧
    (b q (row x)).count true+(b (other q) (row x)).count true=
      (a q (row x)).count true := by decide +kernel

theorem complements (q : R) (w : Tape) (r : right q=true) :
    (b q (strip w)).count true+(b (other q) (strip w)).count true=
      (a q (strip w)).count true := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨e,_,k⟩ := shifted q x r
    have z := ih _ e
    rw [show strip (x::w)=row x ++ strip w by rfl]
    unfold a b at *
    simp only [join,List.count_append,coupled,(tick q x).1]
    omega

end Rule30.TrackSpool.Quotient.Link
