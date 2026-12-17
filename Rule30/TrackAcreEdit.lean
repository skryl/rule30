import Rule30.TrackAcrePlate

/-! Diagnostic writes at one specified tick. Each group has three
distinct signal cells in decreasing site order. The remaining cells
of each plate are fixed zeroes. The word placed here need not obey
the one-hot convention. -/
namespace Rule30.TrackAcre
set_option Elab.async false

abbrev Trio := Bool × Bool × Bool
inductive Stage where | X | Y
open Stage

def atTick : Stage → Nat
  | X => 40
  | Y => 44

def base (s : Stage) (m i : Nat) := lead m i+↑(atTick s)-3
def bottom (s : Stage) (i : Nat) : Nat :=
  match s with
  | X => rail (decide (i=0))
  | Y => 0

theorem loc (m i : Nat) : base X m i=lane m i ∧ base Y m i=lane m i+4 := by
  unfold base lane
  simp only [atTick]
  omega

theorem low (s : Stage) (i : Nat) : bottom s i≤1 := by
  cases s with
  | X => simp only [bottom,rail];split <;> decide
  | Y => simp [bottom]

theorem spread (s : Stage) (m i j : Nat) (e : i<j) :
    base s m j+285≤base s m i := by
  have p := monotone e
  unfold base lead site
  omega

def override (x : Row) (b : Int) (r : Nat) (q : Trio) : Row := fun z =>
  if z=b+3 then q.1 else if z=b+2 then q.2.1 else if z=b+r then q.2.2 else x z

def fill (x : Row) (s : Stage) (m : Nat) (f : Nat → Trio) : Nat → Row
  | 0 => x
  | i+1 => override (fill x s m f i) (base s m i) (bottom s i) (f i)

def edit (x : Row) (s : Stage) (m : Nat) (f : Nat → Trio) := fill x s m f m

theorem below (x : Row) (s : Stage) (m : Nat) (f : Nat → Trio) (i : Nat)
    (z : Int) (h : z<base s m i+285) : fill x s m f i z=x z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := spread s m i (i+1) (by omega)
    rw [fill,override,if_neg (by omega),if_neg (by omega),if_neg (by omega),ih (by omega)]

theorem part (x : Row) (s : Stage) (m : Nat) (f : Nat → Trio) (i : Nat)
    (l : i<m) (z : Int) (h : base s m i≤z) (e : z<base s m i+285) :
    edit x s m f z=override x (base s m i) (bottom s i) (f i) z := by
  have w (k : Nat) (p : i<k) :
      fill x s m f k z=override x (base s m i) (bottom s i) (f i) z := by
    induction k with
    | zero => contradiction
    | succ k ih =>
      by_cases a : i=k
      · subst k
        rw [fill,override,override,below _ _ _ _ _ _ e]
      have d := spread s m i k (by omega)
      have b := low s k
      rw [fill,override,if_neg (by omega),if_neg (by omega),if_neg (by omega),ih (by omega)]
  exact w m l

def inspect (x : Row) (s : Stage) (m i : Nat) : Trio :=
  let b := base s m i
  (x (b+3),x (b+2),x (b+↑(bottom s i)))

theorem installed (x : Row) (s : Stage) (m : Nat) (f : Nat → Trio) (i : Nat) (l : i<m) :
    inspect (edit x s m f) s m i=f i := by
  have k := low s i
  dsimp only [inspect]
  rw [part _ _ _ _ _ l _ (by omega) (by omega),part _ _ _ _ _ l _ (by omega) (by omega),
    part _ _ _ _ _ l _ (by omega) (by omega),override,if_pos rfl,override,
    if_neg (by omega),if_pos rfl,override,if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem eastern (x : Row) (s : Stage) (m : Nat) (f g : Nat → Trio) (i : Nat)
    (p : ∀j,j<i → f j=g j) (z : Int) (h : base s m i+3<z) :
    edit x s m f z=edit x s m g z := by
  have w (k : Nat) : fill x s m f k z=fill x s m g k z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [fill,fill,override,override,ih]
      by_cases a : k<i
      · rw [p k a]
      have e : base s m k≤base s m i := by
        by_cases d : k=i
        · rw [d];omega
        have := spread s m i k (by omega);omega
      have := low s k
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact w m

end Rule30.TrackAcre
