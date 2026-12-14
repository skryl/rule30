import Rule30.Ruler

/-!
Every adjacent pair of digit positions has a physical carry operation.
At the visits of digit i, its whole block takes one of two values.
Its first bit distinguishes them. Either block can drive either value
of the next digit, with no assumption on more distant cells. The map on
the target is a controlled XOR, up to a constant polarity.

For the dependence test, replace only this finite block by its other
phase. Leave the receiving digit alone. All odd visits to the receiving
site now change, and all even ones agree.
-/
namespace Rule30.Ruler
namespace Engine

private theorem drive {x y : Row} {j : Int} (h : ∀ k > j, y k = x k) (n : Nat) :
    frame y n j = (y j ^^ (x j ^^ frame x n j)) := by
  by_cases e : y j = x j
  · have exactAt : frame y n j = frame x n j :=
      same (fun k (hk : j ≤ k) => by
        by_cases eq : j = k
        · rw [← eq]; exact e
        exact h k (by omega)) n j (Int.le_refl _)
    simp [exactAt,e]
  · exact (show ∀ a b c d : Bool, a ≠ b → c ≠ d → c = (a ^^ (b ^^ d)) by decide)
      _ _ _ _ e (front (x:=y) (y:=x) (j:=j) ⟨e,h⟩ n).1

variable (e : Engine)

def fromSite (i : Nat) := site (e.tap i)
def toSite (i : Nat) := site (e.tap (i+1))

theorem order (i : Nat) : e.toSite i < e.fromSite i := by
  have := e.grows i
  unfold fromSite toSite site
  omega

theorem twice (i : Nat) : e.spacing (i+1) = e.spacing i+e.spacing i := by
  unfold spacing
  rw [Nat.pow_succ,← Nat.mul_assoc e.period,Nat.mul_two,Nat.mul_add]

def phaseRow (i t : Nat) (b : Bool) : Row :=
  if b then frame e.x (e.spacing i+t) else frame e.x t

def bias (i t : Nat) :=
  frame e.x t (e.toSite i) ^^ frame e.x (e.spacing i+t) (e.toSite i)

def carries (i t : Nat) (y : Row) (b : Bool) :=
  ∀ j > e.toSite i, y j = e.phaseRow i t b j

theorem input (i t : Nat) {y : Row} {b : Bool} (h : e.carries i t y b) :
    (y (e.fromSite i) ^^ frame e.x t (e.fromSite i)) = b := by
  rw [h _ (e.order i),phaseRow]
  cases b with
  | false => simp
  | true =>
    rw [if_pos rfl]
    exact (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide)
      _ _ (e.shift i t).1

/-- Four cases on the same two register locations, including both
possible initial target values. The source and target are disjoint. -/
theorem controlled (i t : Nat) {y : Row} {b : Bool} (h : e.carries i t y b) :
    frame y (e.spacing i) (e.toSite i) = (y (e.toSite i) ^^ (e.bias i t ^^ b)) := by
  have z := drive h (e.spacing i)
  unfold phaseRow at z
  cases b with
  | false =>
    rw [if_neg (by decide),← add,Nat.add_comm t] at z
    simpa [bias] using z
  | true =>
    rw [if_pos rfl,← add,Nat.add_comm (e.spacing i+t),← Nat.add_assoc,← e.twice] at z
    rw [z,bias]
    exact (show ∀ a b c d : Bool, d ≠ b →
      (a ^^ (c ^^ d)) = (a ^^ ((b ^^ c) ^^ true)) by decide)
        _ _ _ _ (e.shift (i+1) t).1

theorem alternates (i t m : Nat) :
    e.carries i t (frame e.x (e.spacing i*m+t)) (decide (m%2=1)) := by
  intro j hj
  by_cases odd : m%2=1
  · have z := e.intact (i+1) (m/2) (e.spacing i+t) j hj
    rw [e.twice,Nat.add_mul,
        show e.spacing i*(m/2)+e.spacing i*(m/2)+(e.spacing i+t)=e.spacing i*m+t by
          rw [← Nat.mul_add,← Nat.add_assoc,← Nat.mul_succ,show (m/2+m/2).succ=m by omega]] at z
    rw [phaseRow,if_pos (by simp [odd])]
    exact z
  · have z := e.intact (i+1) (m/2) t j hj
    rw [e.twice,Nat.add_mul,← Nat.mul_add,show m/2+m/2=m by omega] at z
    rw [phaseRow,if_neg (by simp [odd])]
    exact z

/-- Each actual visit uses the current digit to update the next one. -/
theorem carry (i t m : Nat) :
    let y := frame e.x (e.spacing i*m+t)
    let b := y (e.fromSite i) ^^ frame e.x t (e.fromSite i)
    b = decide (m%2=1) ∧
    frame e.x (e.spacing i*(m+1)+t) (e.toSite i) =
      (y (e.toSite i) ^^ (e.bias i t ^^ b)) := by
  dsimp only
  have h := e.alternates i t m
  rw [e.input i t h,show e.spacing i*(m+1)+t=e.spacing i*m+t+e.spacing i by
    rw [Nat.mul_succ]; omega,add e.x (e.spacing i*m+t)]
  exact ⟨rfl,e.controlled i t h⟩

/-- The object being exchanged is an actual finite interval from this
orbit. Coordinates are measured relative to the moving origin at t. -/
def swapBlock (i t : Nat) : Row := fun j =>
  if e.toSite i < j ∧ j ≤ e.fromSite i then frame e.x (e.spacing i+t) j else frame e.x t j

theorem untouched (i t : Nat) (j : Int) (h : j ≤ e.toSite i ∨ e.fromSite i < j) :
    e.swapBlock i t j = frame e.x t j := by
  rw [swapBlock,if_neg (by omega)]

theorem source_changed (i t : Nat) :
    e.swapBlock i t (e.fromSite i) ≠ frame e.x t (e.fromSite i) := by
  rw [swapBlock,if_pos ⟨e.order i,Int.le_refl _⟩]
  exact (e.shift i t).1

private theorem swapped (i t : Nat) :
    ∀ j > e.toSite i, e.swapBlock i t j = frame e.x (e.spacing i+t) j := by
  intro j hj
  rw [swapBlock]
  split
  · rfl
  · exact ((e.shift i t).2 j (by change e.fromSite i < j; omega)).symm

/-- The only edit is to the source block. The first receiving bit was
not changed. Odd periods later it is complemented, even periods later
it agrees. This holds at every time t, including arbitrarily late visits. -/
theorem transmits (i t m : Nat) :
    frame (e.swapBlock i t) (e.spacing i*m) (e.toSite i) =
      (frame e.x (e.spacing i*m+t) (e.toSite i) ^^ decide (m%2=1)) := by
  have z := drive (e.swapped i t) (e.spacing i*m)
  rw [← add,e.untouched i t _ (.inl (Int.le_refl _)),
    show e.spacing i+t+e.spacing i*m=e.spacing i*(m+1)+t by rw [Nat.mul_succ]; omega] at z
  have out := (e.carry i t m).2
  rw [(e.carry i t m).1,bias] at out
  rw [z,out]
  exact (show ∀ a b c d : Bool, (a ^^ (b ^^ (c ^^ ((a ^^ b) ^^ d)))) = (c ^^ d)
     by decide) _ _ _ _

end Engine
end Rule30.Ruler
