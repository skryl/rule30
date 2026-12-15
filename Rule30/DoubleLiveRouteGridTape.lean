import Rule30.DoubleLiveRouteGridGate

/-!
All program labels and every displacement in a bounded square are
present on every layer. The program train repeats exactly the same
table. The other train compares each raw unary operand to the
corresponding coordinate, with no dependence on the program.
-/
namespace Rule30.Two.Grid
open Ray (Label Table State)
open Double.Live

def width (h : Nat) := 2*h+1
def layer (m h : Nat) := (m+1)*(width h*width h)
def address (h t i j : Nat) {m : Nat} (q : Label m) :=
  (m+1)*(width h*(width h*t+i)+j)+q.val
def date (h t i j : Nat) {m : Nat} (q : Label m) :=
  64*(span m*address h t i j q)
def size (m h : Nat) := span m*((m+1)*(width h*(width h*(h+1))))

def first {m : Nat} (p : Table m) (h : Nat) : Train := fun k =>
  let q : Label m := ⟨k/span m%(m+1),Nat.mod_lt _ (by omega)⟩
  if k<size m h then program q (p q) (k%span m) else false

def second (m h x y : Nat) : Train := fun k =>
  let r := k/span m/(m+1)
  let i := r/width h%width h
  let j := r%width h
  if k<size m h then operands m (decide (h<x+i)) (decide (h<y+j)) (k%span m)
  else false

variable {m h t i j x y : Nat} {p : Table m} {q : Label m} {z : Row}

def Ready (p : Table m) (h x y : Nat) (z : Row) :=
  Fits z (first p h) (second m h x y)

def board (p : Table m) (h x y w : Nat) : Job where
  b := first p h
  c := second m h x y
  bound := size m h
  word := w
  stopB k l := by simp [first,Nat.not_lt.mpr l]
  stopC k l := by simp [second,Nat.not_lt.mpr l]

private theorem lower {a b c w : Nat} (l : a<b) (e : c<w) : w*a+c<w*b := by
  have g := Nat.mul_le_mul_left w (show a+1≤b from l)
  rw [Nat.mul_succ] at g
  omega

theorem locate (l : t≤h) (a : i<width h) (b : j<width h) (q : Label m)
    {k : Nat} (e : k<span m) : span m*address h t i j q+k<size m h :=
  lower (lower (lower (lower (Nat.lt_succ_of_le l) a) b) q.isLt) e

def Aligned (p : Table m) (h x y t i j : Nat) (q : Label m) (z : Row) :=
  Fits z (drop (first p h) (span m*address h t i j q))
    (drop (second m h x y) (span m*address h t i j q))

theorem Ready.aligned (g : Ready p h x y z) (t i j : Nat) (q : Label m) :
    Aligned p h x y t i j q (run z (date h t i j q)) :=
  Fits.after g _

theorem fields (p : Table m) (x y : Nat) (q : Label m)
    (l : t≤h) (a : i<width h) (b : j<width h) {k : Nat} (e : k<span m) :
    drop (first p h) (span m*address h t i j q) k=program q (p q) k ∧
    drop (second m h x y) (span m*address h t i j q) k=
      operands m (decide (h<x+i)) (decide (h<y+j)) k := by
  let n := span m*address h t i j q
  change drop (first p h) n k=_ ∧ drop (second m h x y) n k=_
  have r : 0<span m := by unfold span;omega
  have v : 0<width h := by unfold width;omega
  have f : 0<m+1 := by omega
  have d : (n+k)/span m=address h t i j q := by
    rw [show n=span m*address h t i j q by rfl,Nat.mul_add_div r,Nat.div_eq_of_lt e,Nat.add_zero]
  have u : (n+k)%span m=k := (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt e)
  have bound : n+k<size m h := locate l a b q e
  simp only [drop,first,second,if_pos bound,d,u,address,
    Nat.mul_add_mod,Nat.mod_eq_of_lt q.isLt,Fin.eta,Nat.mul_add_div f,
    Nat.div_eq_of_lt q.isLt,Nat.add_zero,Nat.mul_add_div v,Nat.div_eq_of_lt b,
    Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,and_self]

theorem Aligned.packet (g : Aligned p h x y t i j q z)
    (l : t≤h) (a : i<width h) (b : j<width h) :
    Packet q (p q) (decide (h<x+i)) (decide (h<y+j)) z :=
  ⟨_,_,g,fun _ e => fields p x y q l a b e⟩

theorem Ready.packet (g : Ready p h x y z) (l : t≤h) (a : i<width h) (b : j<width h)
    (q : Label m) :
    Packet q (p q) (decide (h<x+i)) (decide (h<y+j)) (run z (date h t i j q)) :=
  (g.aligned t i j q).packet l a b

/-- No single data bit depends on both operands. -/
theorem independent (m h k : Nat) :
    (∀ x y y', second m h x y k=second m h x y' k) ∨
    (∀ x x' y, second m h x y k=second m h x' y k) := by
  have single (i : Nat) :
      (∀ a b c, operands m a b i=operands m a c i) ∨
      (∀ a b c, operands m a c i=operands m b c i) := by
    unfold operands
    by_cases u : i=0
    · left;simp [u]
    by_cases v : i=1
    · right;simp [v]
    by_cases l : i=3
    · left;simp [l]
    by_cases r : i<4+bits m
    · left;simp [u,v,l,r]
    simp only [u,v,l,r,if_false]
    generalize (i-(4+bits m))/bits m=d
    match d with
    | 0 | 1 | 2 | 3 | _+6 => exact Or.inl (by intros;rfl)
    | 4 | 5 => exact Or.inr (by intros;rfl)
  by_cases g : k<size m h
  · simp only [second,if_pos g]
    rcases single (k%span m) with a|a
    · exact Or.inl (fun _ _ _ => a _ _ _)
    exact Or.inr (fun _ _ _ => a _ _ _)
  simp [second,g]

end Rule30.Two.Grid
