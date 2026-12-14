import Rule30.Plan.Pass

/-!
A generation over the three colors of a marked cyclic tag system.
The phase stored with a word is the phase at its end. A color records
the phase of a one, rotated so that color two is the mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

abbrev P := Fin 3
abbrev Word := List P
abbrev State := P × Word

structure Table where
  move : P → P
  rule : P → Word

def child (T : Table) (p a : P) := (T.rule a).map (p+·)

def finish (T : Table) : P → Word → P
  | p, [] => p
  | p, a::w => finish T (p+T.move a) w

def out (T : Table) : P → Word → Word
  | _, [] => []
  | p, a::w => child T p a ++ out T (p+T.move a) w

def step (T : Table) (x : State) := (finish T x.1 x.2,out T x.1 x.2)

def Clear (w : Word) := (2:P)∉w

def First (T : Table) : State → Nat → Prop
  | x, 0 => (2:P)∈x.2
  | x, n+1 => Clear x.2 ∧ First T (step T x) n

def History (T : Table) : State → Nat → Word
  | _, 0 => []
  | x, n+1 => x.2 ++ History T (step T x) n

variable {T : Table} {p a b : P} {x : State} {u v : Word} {m n : Nat}

theorem shift (p a b : P) : (p+a)+b=p+(a+b) := by decide +revert
theorem addZero (p : P) : p+0=p := by decide +revert
theorem zeroAdd (p : P) : 0+p=p := by decide +revert
theorem different (p a : P) (h : a≠0) : p≠p+a := by decide +revert
theorem cancel (p a b : P) (h : a+p=b+p) : a=b := by decide +revert

theorem finishJoin (T : Table) (p : P) (u v : Word) :
    finish T p (u++v)=finish T (finish T p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem outJoin (T : Table) (p : P) (u v : Word) :
    out T p (u++v)=out T p u ++ out T (finish T p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,out,out,finish,ih,List.append_assoc]

theorem area (T : Table) (p a : P) : (child T p a).length=(T.rule a).length := by
  simp [child]

theorem no (T : Table) (p a : P) : child T p a=[] ↔ T.rule a=[] := by
  simp [child]

theorem blank : Clear [] := by simp [Clear]
theorem one : Clear (a::u) ↔ a≠2 ∧ Clear u := by simp [Clear,eq_comm]
theorem joined : Clear (u++v) ↔ Clear u ∧ Clear v := by simp [Clear]

theorem spread (T : Table) (x : State) (n : Nat) :
    out T x.1 (History T x n)=History T (step T x) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [History,outJoin,History,←ih (step T x)]
    rfl

theorem First.clear (h : First T x n) (v : m≤n) : Clear (History T x m) := by
  induction m generalizing x n with
  | zero => exact blank
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [First] at h
      rw [History,joined]
      exact ⟨h.1,ih h.2 (by omega)⟩

theorem First.nonempty (h : First T x n) : x.2≠[] := by
  induction n generalizing x with
  | zero => rw [First] at h;intro e;rw [e] at h;contradiction
  | succ n ih =>
    rw [First] at h
    intro e
    apply ih h.2
    simp [step,e,out]

theorem First.enough (h : First T x n) (v : m≤n) :
    m≤(History T x m).length := by
  induction m generalizing x n with
  | zero => omega
  | succ m ih =>
    have a := List.length_pos_iff.mpr h.nonempty
    cases n with
    | zero => omega
    | succ n =>
      rw [First] at h
      have := ih h.2 (by omega)
      rw [History,List.length_append]
      omega

theorem First.before (h : First T x n) (v : m≤n) :
    First T (iterateSource (step T) x m) (n-m) := by
  induction m generalizing x n with
  | zero => exact h
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [First] at h
      rw [Nat.succ_sub_succ_eq_sub,iterateSource]
      exact ih h.2 (by omega)

theorem First.unique (h : First T x n) (g : First T x m) : n=m := by
  induction n generalizing m x with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [First] at h;rw [First] at g
      exact False.elim (g.1 h)
  | succ n ih =>
    cases m with
    | zero =>
      rw [First] at h;rw [First] at g
      exact False.elim (h.1 g)
    | succ m =>
      rw [First] at h;rw [First] at g
      exact congrArg Nat.succ (ih h.2 g.2)

theorem avoid (I : State → Prop) (f : ∀ x, I x → Clear x.2 ∧ I (step T x))
    (g : I x) (h : First T x n) : False := by
  induction n generalizing x with
  | zero => rw [First] at h;exact (f x g).1 h
  | succ n ih =>
    rw [First] at h
    exact ih (f x g).2 h.2

end Rule30.Rotor.Front.Pair.Compass.Triad
