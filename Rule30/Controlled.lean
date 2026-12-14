import Rule30.Arithmetic

/-!
A constructive compiler for strips with freely supplied right-boundary
signals. The same sequence works for every initial state of the strip.
It toggles the target by a prescribed Boolean formula and restores every
other cell, including all the temporary cells, regardless of their previous
values. Realizing an arbitrary such sequence by an autonomous exterior is
a separate question.
-/
namespace Rule30.Controlled
open Arithmetic

/-- The requested width is supplied at compile time. -/
structure Program (f : Transform) where
  word : Nat → List Signal
  correct : ∀ m x, Agree m (scan (word m) x) (f x)

variable {f g h : Transform}

def Program.thenDo (af : Program f) (ag : Program g) : Program (g ∘ f) where
  word m := af.word m ++ ag.word m
  correct m x i hi := by
    rw [scan_append, (packet _).preserve (af.correct m x) i hi, ag.correct m (f x) i hi]
    rfl

def Program.as (af : Program f) (eq : ∀ x, f x = g x) : Program g where
  word := af.word
  correct m x := by rw [← eq]; exact af.correct m x

theorem Program.lawful (af : Program f) : Unitriangular f := by
  intro x y i h
  rw [← af.correct (i+1) x i (by omega),← af.correct (i+1) y i (by omega)]
  exact packet _ _ _ _ h

def signal (s : Signal) : Program (act s) where
  word _ := [s]
  correct _ _ _ _ := rfl

def idle : Program id where
  word _ := []
  correct _ _ _ _ := rfl

def root : Transform := act (false,false)

def base : Program root := signal _

private theorem root_repeat (n : Nat) (x : Tape) :
    scan (List.replicate n (false,false)) x = iterate root n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change scan _ (root x) = _
    rw [ih]
    simpa [Nat.add_comm] using (iterate_add root 1 n x).symm

def prev (x : Tape) : Tape
  | 0 => x 0
  | 1 => x 1 ^^ x 0
  | i+2 => x (i+2) ^^ (prev x (i+1) || prev x i)

@[simp] theorem undo (x : Tape) : prev (root x) = x := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => simp [prev, root, act,drive]
    | 1 => simp [prev, root, act,drive,Bool.xor_assoc]
    | i+2 =>
      rw [prev, ih _ (by omega),ih _ (by omega)]
      simp [root, act,drive,Bool.xor_assoc]

@[simp] theorem redo (x : Tape) : root (prev x) = x := by
  funext i
  match i with
  | 0 => simp [prev, root, act,drive]
  | 1 => simp [prev, root, act,drive,Bool.xor_assoc]
  | i+2 => simp [root,act,drive,prev,Bool.xor_assoc]

/-- Recover the inverse on m cells by the other 2^m - 1 steps of the cycle. -/
def reverse : Program prev where
  word m := List.replicate (2^m-1) (false,false)
  correct m x := by
    have h := base.lawful.exponent m (prev x)
    rw [show 2^m=1+(2^m-1) by have := Nat.pow_pos (a:=2) (n:=m) (by decide); omega,
      iterate_add] at h
    rw [root_repeat]
    simpa [iterate] using h

def Program.through (af : Program f) (eq : ∀ x, root (f x) = g (root x)) : Program g :=
  ((reverse.thenDo af).thenDo base).as (fun x => by simp [eq])

def Program.afterRoot (af : Program f) (eq : ∀ x, f x = g (root x)) : Program g :=
  (reverse.thenDo af).as (fun x => by simp [eq])

abbrev Test := Tape → Bool
def Small (n : Nat) (p : Test) := ∀ x y, Agree n x y → p x = p y

def put (x : Tape) (j : Nat) (b : Bool) : Tape :=
  fun i => if i = j then x i ^^ b else x i

def gate (j : Nat) (p : Test) : Transform := fun x => put x j (p x)

def unit : Test := fun _ => true
def bit (i : Nat) : Test := fun x => x i
def past (i : Nat) : Test := fun x => prev x i

variable {j k l m i : Nat} {p q r : Test}

@[simp] theorem put_here (x : Tape) (j : Nat) (b : Bool) : put x j b j = (x j ^^ b) := by
  simp [put]

theorem put_other (h : i ≠ j) (x : Tape) (b : Bool) : put x j b i = x i := if_neg h

theorem put_before (x : Tape) (b : Bool) (h : i ≤ j) : Agree i (put x j b) x :=
  fun _ hi => put_other (by omega) _ _

theorem Small.put_eq (s : Small i p) (x : Tape) (b : Bool) (h : i ≤ j) :
    p (put x j b) = p x := s _ _ (put_before _ _ h)

theorem Small.mono (s : Small i p) (h : i ≤ j) : Small j p :=
  fun x y e => s _ _ (fun _ hk => e _ (by omega))

theorem Small.neg (s : Small i p) : Small i (fun x => !p x) :=
  fun x y e => by simp only [s x y e]

theorem Small.both (s : Small i p) (t : Small i q) : Small i (fun x => p x && q x) :=
  fun x y e => by simp only [s x y e,t x y e]

theorem unit_small : Small i unit := fun _ _ _ => rfl

theorem bit_small (h : i < j) : Small j (bit i) := fun _ _ e => e _ h

theorem past_small (h : i < j) : Small j (past i) :=
  fun _ _ e => reverse.lawful.preserve e _ h

theorem past_put (i : Nat) (x : Tape) (b : Bool) :
    past i (put x i b) = (past i x ^^ b) := by
  have h := reverse.lawful (put x i b) x i (put_before _ _ (Nat.le_refl _))
  rw [put_here] at h
  unfold past
  generalize prev (put x i b) i = u, prev x i = v, x i = w at *
  cases u <;> cases v <;> cases w <;> cases b <;> first | rfl | contradiction

@[simp] theorem twice (x : Tape) (i : Nat) (b : Bool) : put (put x i b) i b = x := by
  funext j
  by_cases eq : i = j
  · subst j; simp [Bool.xor_assoc]
  simp [put,Ne.symm eq]

theorem interchange (x : Tape) (a b : Bool) (h : i ≠ j) :
    put (put x i a) j b = put (put x j b) i a := by
  funext k
  by_cases ik : k = i
  · subst k; simp [put,h]
  by_cases jk : k = j
  · subst k; simp [put,Ne.symm h]
  simp [put,ik,jk]

/-- Compose two toggles at one target. -/
def plus (ap : Program (gate i p)) (aq : Program (gate i q))
    (sq : Small i q) (eq : ∀ x, (p x ^^ q x) = r x) : Program (gate i r) :=
  (ap.thenDo aq).as (fun x => by
    simp only [Function.comp_apply,gate,sq.put_eq _ _ (Nat.le_refl _)]
    funext j
    by_cases e : j = i
    · subst j; simp [Bool.xor_assoc,eq]
    simp [put,e])

/-- A pair of gates followed by the same pair again produces a Boolean
difference on the later target. The earlier target is restored. -/
def difference (ap : Program (gate i p)) (aq : Program (gate j q)) (lt : i < j)
    (sp : Small i p) (sq : Small j q)
    (eq : ∀ x, (q (put x i (p x)) ^^ q x) = r x) : Program (gate j r) :=
  (((ap.thenDo aq).thenDo ap).thenDo aq).as (fun x => by
    simp only [Function.comp_apply,gate]
    rw [sp.put_eq _ _ (Nat.le_of_lt lt),sp.put_eq _ _ (Nat.le_refl _),
      interchange (put x i (p x)) _ _ (Ne.symm (Nat.ne_of_lt lt)), twice,sq.put_eq _ _ (Nat.le_refl _)]
    funext k
    by_cases e : k = j
    · subst k; simp [Bool.xor_assoc,eq]
    simp [put,e])

def negateTest (a : Program (gate i p)) (x : Program (gate i unit)) :
    Program (gate i (fun v => !p v)) :=
  plus a x unit_small (fun v => by simp [unit])

def removeNeg (a : Program (gate i (fun v => !p v))) (x : Program (gate i unit)) :
    Program (gate i p) :=
  plus a x unit_small (fun v => by simp [unit])

def rootX : Program (gate 0 unit) :=
  (signal (false,true)).afterRoot (fun x => by
    funext i
    match i with
    | 0 => simp [root,gate,put,unit,act,drive]
    | 1 => rfl
    | _+2 => rfl)

def rootNeg : Program (gate 1 (fun x => !(bit 0 x))) :=
  ((signal (true,false)).thenDo rootX).afterRoot (fun x => by
    funext i
    match i with
    | 0 => simp [root,gate,put,unit,act,drive]
    | 1 =>
      simp [root,gate,put,unit,act,drive,bit]
    | _+2 => rfl)

def rootNextX : Program (gate 1 unit) :=
  difference rootX rootNeg (by decide) unit_small (bit_small (by decide)).neg (fun x => by
    simp [bit,unit])

def rootNext : Program (gate 1 (bit 0)) := removeNeg rootNeg rootNextX

def predecessor (x : Tape) : Nat → Bool
  | 0 => false
  | j+1 => x j

@[simp] theorem root_zero (x : Tape) : root x 0 = x 0 := by simp [root,act,drive]

theorem root_succ (x : Tape) (j : Nat) :
    root x (j+1) = (x (j+1) ^^ (x j || predecessor x j)) := by
  cases j <;> rfl

private theorem disjoin (x y z : Bool) :
    ((x ^^ z) || y) = ((x || y) ^^ (z && !y)) := by decide +revert

/-- One input change has three possible contributions after one step. -/
theorem root_put (x : Tape) (i : Nat) (b : Bool) :
    root (put x i b) =
      put (put (put (root x) (i+2) (b && !x (i+1)))
        (i+1) (b && !(predecessor x i))) i b := by
  funext j
  by_cases eq : j = i
  · subst j
    rw [put_here,put_other (by omega),put_other (by omega)]
    cases i with
    | zero => simp
    | succ n =>
      rw [root_succ,root_succ,put_here,put_other (by omega)]
      have same : predecessor (put x (n+1) b) n = predecessor x n := by
        cases n with
        | zero => rfl
        | succ n => exact put_other (by omega) _ _
      rw [same]
      simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  rw [put_other eq]
  by_cases next : j = i+1
  · subst j
    rw [put_here,put_other (by omega),root_succ,root_succ,put_here,put_other (by omega)]
    have same : predecessor (put x i b) i = predecessor x i := by
      cases i with
      | zero => rfl
      | succ i => exact put_other (by omega) _ _
    rw [same,disjoin,Bool.xor_assoc]
  rw [put_other next]
  by_cases later : j = i+2
  · subst j
    rw [put_here,root_succ,root_succ,put_other (by omega),put_other (by omega),
      predecessor,predecessor,put_here,Bool.or_comm,disjoin,Bool.or_comm (x i),Bool.xor_assoc]
  rw [put_other later]
  cases j with
  | zero => rw [root_zero,root_zero,put_other eq]
  | succ j =>
    rw [root_succ,root_succ,put_other eq,put_other (by omega)]
    have same : predecessor (put x i b) j = predecessor x j := by
      cases j with
      | zero => rfl
      | succ j => exact put_other (by omega) _ _
    rw [same]

def prior (i : Nat) : Test := fun v => predecessor v i
def priorPast (i : Nat) : Test := fun v => predecessor (prev v) i

theorem prior_small : Small i (prior i) := by
  cases i with
  | zero => exact fun _ _ _ => rfl
  | succ k => exact bit_small (Nat.lt_succ_self k)

theorem priorPast_small : Small i (priorPast i) := by
  cases i with
  | zero => exact fun _ _ _ => rfl
  | succ k => exact past_small (Nat.lt_succ_self k)

/-- At position i obtain a NOT, a CNOT from the previous site, and
the same CNOT on the previous site's value one inverse step earlier. -/
structure Stage (i : Nat) where
  x : Program (gate i unit)
  c : Program (gate i (prior i))
  u : Program (gate i (priorPast i))

private def zero : Stage 0 where
  x := rootX
  c := idle.as (fun x => by funext i; cases i <;> simp [gate,put,prior,predecessor])
  u := idle.as (fun x => by funext i; cases i <;> simp [gate,put,priorPast,predecessor])

private def first : Stage 1 where
  x := rootNextX
  c := rootNext
  u := rootNext

def jump (ap : Program (gate i p)) (aq : Program (gate j (bit i))) (lt : i < j)
    (s : Small i p) : Program (gate j p) :=
  difference ap aq lt s (bit_small lt) (fun x => by
    simp [bit]
    cases x i <;> cases p x <;> rfl)

/-- An earlier NOT, transported through one step, creates an inverse
control two cells farther along after cancelling the lower two changes. -/
private def nextNeg (a : Stage i) (b : Stage (i+1)) :
    Program (gate (i+2) (fun v => !past (i+1) v)) :=
  let neg := negateTest (jump a.u b.c (Nat.lt_succ_self _) priorPast_small) b.x
  (((a.x.thenDo base).thenDo a.x).thenDo neg).afterRoot (fun x => by
    simp only [Function.comp_apply, gate, unit, root_put,Bool.true_and,twice]
    rw [priorPast_small.put_eq _ _ (by omega),priorPast_small.put_eq _ _ (by omega)]
    simp [priorPast,past])

private def nextX (b : Stage (i+1)) (n : Program (gate (i+2) (fun v => !past (i+1) v))) :
    Program (gate (i+2) unit) :=
  difference b.x n (by omega) unit_small (past_small (by omega)).neg (fun x => by
    simp [past_put,unit])

private def firstCopy (a : Stage 1) (u : Program (gate 2 (past 1))) :
    Program (gate 2 (bit 1)) :=
  plus u (difference a.c u (by decide) prior_small (past_small (by decide))
    (r:=bit 0) (fun v => by simp [past_put,bit,prior,predecessor]; cases past 1 v <;> simp))
    (bit_small (by decide)) (fun v => by simp [past,prev,bit,Bool.xor_assoc])

def mix (i : Nat) : Test := fun v => past i v && bit (i+2) v

theorem mix_small : Small (i+3) (mix i) :=
  (past_small (by omega)).both (bit_small (by omega))

/-- Transporting a CNOT, rather than a NOT, gives a product. -/
def cross (b : Stage (i+1)) : Program (gate (i+3) (mix i)) :=
  ((b.c.thenDo base).thenDo b.u).afterRoot (fun x => by
    simp only [Function.comp_apply,gate,prior,predecessor,root_put]
    rw [priorPast_small.put_eq _ _ (by omega),priorPast_small.put_eq _ _ (by omega),
      priorPast_small.put_eq _ _ (by omega)]
    have eq : mix i (root x) = (x i && !x (i+2)) := by
      simp only [mix,past,bit,undo,root_succ,predecessor]
      cases x i <;> simp
    rw [eq]
    have off (u : Tape) (n : Nat) : put u n false = u := by
      funext k
      by_cases e : k=n <;> simp [put,e]
    simp [priorPast,predecessor,off])

private def laterCopy (a : Stage i) (b : Stage (i+1)) : Program (gate (i+3) (bit (i+2))) :=
  difference a.x (cross b) (by omega) unit_small mix_small (fun v => by
    simp only [mix,past_put,unit,bit,put_other (show i+2≠i by omega)]
    cases v (i+2) <;> cases past i v <;> rfl)

private def complete : (i : Nat) → Program (gate (i+2) (past (i+1))) →
    (∀ j, j < i+2 → Stage j) → Program (gate (i+2) (bit (i+1)))
  | 0, u, prev => firstCopy (prev 1 (by decide)) u
  | j+1, _, prev => laterCopy (prev j (by omega)) (prev (j+1) (by omega))

def stage : (i : Nat) → Stage i
  | 0 => zero
  | 1 => first
  | i+2 =>
    let a := stage i
    let b := stage (i+1)
    let n := nextNeg a b
    let x := nextX b n
    let u := removeNeg n x
    ⟨x,complete i u (fun j _ => stage j),u⟩
termination_by i => i

def copy (i : Nat) : (j : Nat) → i < j → Program (gate j (bit i))
  | 0, lt => False.elim (by omega)
  | j+1, lt =>
    if h : i < j then
      jump (copy i j h) (stage (j+1)).c (by omega) (bit_small h)
    else by
      have e : i = j := by omega
      subst j; exact (stage (i+1)).c

def product (i j : Nat) : Test := fun v => bit i v && bit j v

private def extract (small : i < k) : Program (gate (k+3) (product i (k+2))) :=
  difference (copy i k small) (cross (stage (k+1))) (by omega) (bit_small small)
    mix_small (fun v => by
      simp only [mix,past_put,product,bit,put_other (show k+2≠k by omega)]
      cases v (k+2) <;> cases past k v <;> cases v i <;> rfl)

/-- A Toffoli with two unconstrained controls before the last three positions. -/
def toffoli (i j k : Nat) (hi : i < k) (hj : j < k+2) :
    Program (gate (k+3) (product i j)) :=
  difference (copy j (k+2) hj) (extract hi) (by omega) (bit_small hj)
    ((bit_small (by omega)).both (bit_small (by omega))) (fun v => by
      simp only [product,bit,put_here,put_other (show i≠k+2 by omega)]
      cases v i <;> cases v j <;> cases v (k+2) <;> rfl)

def combine (a : Program (gate i p)) (b : Program (gate j q))
    (sp : Small i p) (sq : Small j q) (h : i < j) (hi : i < k) (hj : j < k+2) :
    Program (gate (k+3) (fun v => p v && q v)) :=
  let mid := difference a (toffoli i j k hi hj) (by omega) sp
    ((bit_small (by omega)).both (bit_small (by omega))) (r := fun x => p x && x j)
    (fun v => by
      simp only [product,bit,put_here,put_other (show j≠i by omega)]
      cases v i <;> cases v j <;> cases p v <;> rfl)
  difference b mid (by omega) sq ((sp.mono (by omega)).both (bit_small (by omega)))
    (fun v => by
      simp only [put_here,sp.put_eq _ _ (Nat.le_of_lt h)]
      cases p v <;> cases v j <;> cases q v <;> rfl)

inductive Formula (n : Nat) where
  | one
  | read (i : Fin n)
  | neg (p : Formula n)
  | conj (p q : Formula n)
deriving Repr

namespace Formula
variable {n : Nat}

def eval : Formula n → Test
  | .one => unit
  | .read i => bit i.val
  | .neg p => fun x => !p.eval x
  | .conj p q => fun x => p.eval x && q.eval x

def depth : Formula n → Nat
  | .one | .read _ => 0
  | .neg p => p.depth
  | .conj p q => max p.depth q.depth + 1

theorem small (p : Formula n) : Small n p.eval := by
  induction p with
  | one => exact unit_small
  | read i => exact bit_small i.isLt
  | neg _ ih => exact ih.neg
  | conj _ _ ih jh => exact ih.both jh

/-- Four extra positions suffice per nested conjunction. Negation
requires no extra workspace. -/
def compile : (p : Formula n) → (j : Nat) → n+4*p.depth ≤ j → Program (gate j p.eval)
  | .one, j, _ => (stage j).x
  | .read i, j, le => copy i.val j (by omega)
  | .neg p, j, le => negateTest (compile p j le) (stage j).x
  | .conj p q, j, le => by
    simp only [depth] at le
    let i := n + 4 * max p.depth q.depth
    let a := compile p i (by unfold i;omega)
    let b := compile q (i+1) (by unfold i;omega)
    have result := combine (k:=j-3) a b
      (p.small.mono (by unfold i;omega)) (q.small.mono (by unfold i;omega))
      (by omega) (by unfold i;omega) (by unfold i;omega)
    rw [show j-3+3=j by omega] at result
    exact result

def controls (p : Formula n) (j : Nat) (le : n+4*p.depth ≤ j) (width : Nat) :=
  (p.compile j le).word width

/-- One control word for the formula, independent of the input, target
bit and scratch space. All other bits in the strip are restored. -/
theorem computes (p : Formula n) (j width : Nat) (le : n+4*p.depth ≤ j)
    (x : Tape) (i : Nat) (inStrip : i < width) :
    scan (p.controls j le width) x i = if i=j then x i ^^ p.eval x else x i :=
  (p.compile j le).correct width x i inStrip

end Formula
end Rule30.Controlled
