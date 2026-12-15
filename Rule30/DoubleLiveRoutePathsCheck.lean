import Rule30.DoubleLiveRouteGridBits

/-!
A local certificate for ordinary two-counter computation. Guess a
move and successor label at each depth. Each edge has two independent
checks, one table bit and one signed threshold of one input. Last
check is the halt bit of the claimed last label. The layout is
constructed from the guesses alone.
-/
namespace Rule30.Two.Paths
open Ray (Label Table State)

inductive Move | incX | incY | decX | zeroX | decY | zeroY | wait
  deriving Repr, DecidableEq

abbrev Edge (m : Nat) := Move × Label m
abbrev Path (m : Nat) := List (Edge m)

structure Place (m : Nat) where
  pc : Label m
  dx : Int
  dy : Int
  deriving Repr, DecidableEq

inductive Atom (m : Nat)
  | entry (q : Label m) (e : Edge m)
  | first (d : Int) (positive : Bool)
  | second (d : Int) (positive : Bool)
  | one
  | terminal (q : Label m)
  deriving Repr, DecidableEq

variable {m : Nat}

def lookup (p : Table m) (q : Label m) (e : Edge m) : Bool :=
  match p q,e.1 with
  | .incX r,.incX | .incY r,.incY | .decX r _,.decX | .decX _ r,.zeroX
  | .decY r _,.decY | .decY _ r,.zeroY => decide (e.2=r)
  | .halt,.wait => decide (e.2=q)
  | _,_ => false

def read (p : Table m) (x y : Nat) : Atom m → Bool
  | .entry q e => lookup p q e
  | .first d u => decide (0<(x:Int)+d) == u
  | .second d u => decide (0<(y:Int)+d) == u
  | .one => true
  | .terminal q => decide (p q=.halt)

def flag (r : Place m) : Move → Atom m
  | .decX => .first r.dx true
  | .zeroX => .first r.dx false
  | .decY => .second r.dy true
  | .zeroY => .second r.dy false
  | _ => .one

def shift (r : Place m) (e : Edge m) : Place m :=
  ⟨e.2,match e.1 with | .incX => r.dx+1 | .decX => r.dx-1 | _ => r.dx,
       match e.1 with | .incY => r.dy+1 | .decY => r.dy-1 | _ => r.dy⟩

def draft (r : Place m) : Path m → List (Atom m)
  | [] => [.terminal r.pc]
  | e::w => .entry r.pc e :: flag r e.1 :: draft (shift r e) w

def check (p : Table m) (x y : Nat) (r : Place m) (w : Path m) :=
  (draft r w).all (read p x y)

theorem width (r : Place m) (w : Path m) : (draft r w).length=2*w.length+1 := by
  induction w generalizing r with
  | nil => rfl
  | cons e w ih => rw [draft,List.length_cons,List.length_cons,List.length_cons,ih];omega

/-- For verification only. Neither this function nor the true run
is an input to the draft, literal reader or physical tape. -/
def chosen (p : Table m) (s : State m) : Edge m :=
  match p s.pc with
  | .incX q => (.incX,q)
  | .incY q => (.incY,q)
  | .decX a b => if s.x=0 then (.zeroX,b) else (.decX,a)
  | .decY a b => if s.y=0 then (.zeroY,b) else (.decY,a)
  | .halt => (.wait,s.pc)

def history (p : Table m) (s : State m) : Nat → Path m
  | 0 => []
  | k+1 => chosen p s :: history p (step p s) k

theorem history_length (p : Table m) (s : State m) (k : Nat) :
    (history p s k).length=k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [history,List.length_cons,ih]

def Realizes (r : Place m) (s : State m) (x y : Nat) :=
  r.pc=s.pc ∧ (x:Int)+r.dx=s.x ∧ (y:Int)+r.dy=s.y

variable {r : Place m} {s : State m} {x y : Nat}

theorem Realizes.valid (g : Realizes r s x y) (p : Table m) (e : Edge m) :
    (lookup p r.pc e=true ∧ read p x y (flag r e.1)=true) ↔ e=chosen p s := by
  obtain ⟨a,b,c⟩ := g
  rcases e with ⟨d,v⟩
  rw [a]
  unfold lookup chosen
  cases p s.pc <;> cases d <;>
    simp [flag,read,b,c] <;> split <;> simp_all <;> omega

theorem Realizes.after (g : Realizes r s x y) (p : Table m) :
    Realizes (shift r (chosen p s)) (step p s) x y := by
  obtain ⟨a,b,c⟩ := g
  unfold step chosen
  cases p s.pc <;> by_cases u : s.x=0 <;> by_cases v : s.y=0 <;>
    simp [shift,Realizes,a,u,v] <;> omega

theorem Realizes.check (g : Realizes r s x y) (p : Table m) (w : Path m) :
    Paths.check p x y r w=true ↔
    w=history p s w.length ∧ stopped p (iterateSource (step p) s w.length) := by
  induction w generalizing r s with
  | nil =>
    simp [Paths.check,draft,read,g.1,history,stopped,iterateSource]
  | cons e w ih =>
    rw [Paths.check,draft,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,
      ← and_assoc,read,g.valid,List.length_cons,history,iterateSource,List.cons.injEq]
    by_cases f : e=chosen p s
    · subst e
      rw [← Paths.check,ih (g.after p)]
      simp
    simp [f]

end Rule30.Two.Paths
