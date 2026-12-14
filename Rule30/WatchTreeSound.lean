import Rule30.WatchTree

namespace Rule30.Watched.Control.Edge.Descent.Tree

theorem rank_step (t : Tree) (x : Nat) :
    t.rank x=(t.child (x.testBit 0)).rank (x >>> 1) := by
  cases t <;> cases e : x.testBit 0 <;> simp [rank,child,left,right,e]

theorem rank_seek (t : Tree) (d x : Nat) :
    t.rank x=(t.seek d x).rank (x >>> d) := by
  induction d generalizing t x with
  | zero => simp [seek]
  | succ d ih =>
    rw [seek,rank_step,ih,←Nat.shiftRight_add,Nat.add_comm 1 d]

theorem seek_match {x y d : Nat} (h : Match x y d) (t : Tree) :
    t.seek d x=t.seek d y := by
  induction d generalizing t x y with
  | zero => rfl
  | succ d ih =>
    rw [seek,seek,h 0 (by omega)]
    apply ih
    intro j hj
    simp only [Nat.testBit_shiftRight,h (1+j) (by omega)]

variable {t : Tree} {n : Nat}

theorem limit (h : t.bounded n=true) : t.ceiling≤n := by
  cases t <;> simp_all [bounded,ceiling]

theorem follow (h : t.bounded n=true) (b : Bool) :
    (t.child b).bounded t.ceiling=true := by
  cases t <;> cases b <;> simp_all [bounded,ceiling,child,left,right]

theorem within (h : t.bounded n=true) (x : Nat) : t.rank x≤t.ceiling := by
  induction t generalizing n x with
  | leaf => exact Nat.le_refl _
  | fork r a b ia ib =>
    simp only [bounded,Bool.and_eq_true] at h
    rw [rank,ceiling]
    split
    · exact Nat.le_trans (ib h.2 _) (limit h.2)
    · exact Nat.le_trans (ia h.1.2 _) (limit h.1.2)

theorem stays (h : t.bounded n=true) (d x : Nat) :
    ∃ m, (t.seek d x).bounded m=true := by
  induction d generalizing n t x with
  | zero => exact ⟨n,h⟩
  | succ d ih => rw [seek]; exact ih (follow h _) _

theorem accepts_lower {p : Bool} {f s a b : Nat} (ab : a≤b)
    (h : accepts p f s b=true) : accepts p f s a=true := by
  cases p <;> simp [accepts] at * <;> omega

theorem safe {s t : Tree} {p : Bool} {f : Nat}
    (h : t.bounded n=true) (e : enough p f s t=true) (x y : Nat) :
    accepts p f (s.rank x) (t.rank y)=true := by
  cases s with
  | leaf r => exact accepts_lower (within h _) e
  | fork => contradiction

end Rule30.Watched.Control.Edge.Descent.Tree
