import Rule30.CompassBellCrestPivotResult

namespace Rule30.HiddenTile.Difference.Pivot

def matrix (u v : List Bool) := u.flatMap fun a => v.map fun b => a==b
def threshold (w : List Bool) := w.length*w.length/2
def uneven (w : List Bool) := decide (w.count true≠w.count false)

theorem counts (w : List Bool) : w.count true+w.count false=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [List.count_cons] <;> omega

theorem column (a : Bool) (v : List Bool) :
    (v.map fun b => a==b).count true=v.count a := by
  induction v with
  | nil => rfl
  | cons b v ih => cases a <;> cases b <;> simp_all [List.count_cons]

theorem dimensions (u v : List Bool) :
    (matrix u v).length=u.length*v.length ∧
    (matrix u v).count true=u.count true*v.count true+u.count false*v.count false := by
  induction u with
  | nil => simp [matrix]
  | cons a u ih =>
    rw [show matrix (a::u) v=(v.map fun b => a==b)++matrix u v by simp [matrix],
      List.length_append,List.length_map,List.count_append,column,ih.1,ih.2,
      List.length_cons,Nat.add_mul,Nat.one_mul]
    cases a <;> simp [List.count_cons,Nat.add_mul] <;> omega

theorem square (a b : Nat) :
    (a+b)*(a+b)/2≤a*a+b*b ∧ ((a+b)*(a+b)/2=a*a+b*b ↔ a=b) := by
  have cases (m n : Nat) (h : m≤n) :
      (m+n)*(m+n)/2≤m*m+n*n ∧ ((m+n)*(m+n)/2=m*m+n*n ↔ m=n) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    by_cases z : d=0
    · subst d;simp only [Nat.add_zero,Nat.add_mul,Nat.mul_add,iff_true];constructor <;> omega
    have p := Nat.mul_pos (by omega : 0<d) (by omega : 0<d)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d m]
    omega
  by_cases l : a≤b
  · exact cases a b l
  have q := cases b a (by omega)
  rw [Nat.add_comm b a,Nat.add_comm (b*b),eq_comm (a:=b) (b:=a)] at q
  exact q

theorem total (w : List Bool) : threshold w≤(matrix w w).count true ∧
    choose (threshold w) (matrix w w)=uneven w := by
  have z := square (w.count true) (w.count false)
  rw [counts] at z
  rw [threshold,choose,uneven,(dimensions _ _).2]
  exact ⟨z.1,by congr 1;apply propext;omega⟩

def balanced (a b : Bool) : Encoding where
  left := west
  right := Station.code.right
  start := fun w => base (threshold w) (matrix w w).length
  data := fun w => patch a b (threshold w) (matrix w w)

def date (w : List Bool) := stop (threshold w) (w.length*w.length)

theorem samples (a b : Bool) (w : List Bool) :
    let x := run ((balanced a b).row w) (date w)
    x (-28)=(!a) ∧ x (-21)=b ∧ x (-9)=uneven w := by
  rw [date,←(dimensions w w).1,←(total w).2]
  exact physical _ _ _ _ (total w).1

theorem complete (a b : Bool) (w : List Bool) :
    Outcome ((balanced a b).row w) 0 (answer a b (uneven w)) (date w+due a b (uneven w) false) := by
  rw [date,←(dimensions w w).1,←(total w).2]
  exact all _ _ _ _ (total w).1

theorem detects (a b : Bool) (w : List Bool) :
    detector.eventually ((balanced a b).row w) ↔ answer a b (uneven w)=true :=
  outcome (complete _ _ _)

end Rule30.HiddenTile.Difference.Pivot
