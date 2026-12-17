import Rule30.GridProductParity

/-!
Every odd tick at any fixed station begins a nonlinear two-tick
update. The current sample and the next two literal inputs are three
independent arguments. The part of the initial row strictly east of
all three determines only three polarity bits.
-/
namespace Rule30.Grid.Product

def put (x : Row) (i : Int) (a b c : Bool) : Row := fun j =>
  if j=i then a else if j=i-1 then b else if j=i-2 then c else x j

theorem first {x : Row} {i : Int} (b c d e : Bool) :
    Rightmost (put x i false b c) (put x i true d e) i := by
  constructor
  · simp [put]
  intro j l
  simp (disch := omega) only [put,if_neg]

theorem second {x : Row} {i : Int} (a b c : Bool) :
    Rightmost (put x i a false b) (put x i a true c) (i-1) := by
  constructor
  · simp [put,show i-1≠i by omega]
  intro j l
  simp (disch := omega) only [put,if_neg]

theorem final_cell {x : Row} {i : Int} (a b : Bool) :
    Rightmost (put x i a b false) (put x i a b true) (i-2) := by
  constructor
  · simp [put,show i-2≠i by omega,show i-2≠i-1 by omega]
  intro j l
  simp (disch := omega) only [put,if_neg]

theorem square (x : Row) (i : Int) :
    Square (put x i false false false) (put x i true false false)
      (put x i false true false) (put x i true true false) i :=
  ⟨first _ _ _ _,first _ _ _ _,second _ _ _,second _ _ _⟩

def old (x : Row) (i : Int) (t : Nat) := run (put x i false false false) t (i+↑t)
def out (x : Row) (i : Int) (t : Nat) (a b : Bool) :=
  run (put x i a b false) (t+2) (i+↑t)

theorem truth (x : Row) (i : Int) (t : Nat) :
    (out x i t false false ^^ out x i t true false ^^
      out x i t false true ^^ out x i t true true)=decide (t%2=1) := by
  have h := product (square x i) (by simp (disch := omega) [mixed,put]) (t+2)
  rw [show i+↑(t+2:Nat)-2=i+↑t by omega,show (t+2)%2=t%2 by omega] at h
  exact h

theorem value (x : Row) (i : Int) (t : Nat) (a b c : Bool) :
    run (put x i a b c) t (i+↑t)=(old x i t ^^ a) := by
  cases a with
  | false =>
    rw [Bool.xor_false,old]
    apply light_cone
    intro j l _
    simp (disch := omega) only [put,if_neg]
  | true =>
    rw [Bool.xor_true]
    exact (show ∀ p q : Bool,q≠p → p= !q by decide) _ _
      (((first false false b c (x:=x) (i:=i)).after t).1)

theorem next_value (x : Row) (i : Int) (t : Nat) (a b c : Bool) :
    run (put x i a b c) (t+2) (i+↑t)=(out x i t a b ^^ c) := by
  cases c with
  | false => rw [Bool.xor_false];rfl
  | true =>
    have h := ((final_cell a b (x:=x) (i:=i)).after (t+2)).1
    rw [show i-2+↑(t+2:Nat)=i+↑t by omega] at h
    rw [Bool.xor_true]
    exact (show ∀ p q : Bool,q≠p → p= !q by decide) _ _ h

structure Mask where
  left : Bool
  right : Bool
  target : Bool
deriving Repr, DecidableEq

def applyGate (s : Mask) (a b c : Bool) :=
  c ^^ s.target ^^ ((a ^^ s.left) && (b ^^ s.right))

def build (r x y z : Bool) : Mask :=
  ⟨r ^^ x ^^ z,x ^^ y,x ^^ ((x ^^ z) && (x ^^ y))⟩

def mask (x : Row) (i : Int) (t : Nat) := build (old x i t)
  (out x i t false false) (out x i t true false) (out x i t false true)

theorem product_form (r : Bool) (f : Bool → Bool → Bool) (a b c : Bool)
    (h : (f false false ^^ f true false ^^ f false true ^^ f true true)=true) :
    (f a b ^^ c)=applyGate (build r (f false false) (f true false) (f false true))
      (r ^^ a) b c := by
  have g : ∀ r x y z w a b c : Bool,(x ^^ y ^^ z ^^ w)=true →
      ((if a then (if b then w else y) else (if b then z else x)) ^^ c)=
        applyGate (build r x y z) (r ^^ a) b c := by decide
  have e := g r _ _ _ _ a b c h
  cases a <;> cases b <;> exact e

theorem evaluated (x : Row) (i : Int) (t : Nat) (l : t%2=1) (a b c : Bool) :
    let y := put x i a b c
    run y (t+2) (i+↑t)=applyGate (mask x i t) (run y t (i+↑t)) b c := by
  dsimp only
  rw [value,next_value]
  exact product_form _ (out x i t) _ _ _ ((truth _ _ _).trans (decide_eq_true l))

/-- Fix the initial row only strictly to the east of ray i. Every
choice of the three argument cells and the entire lower tape is
allowed. The same mask works for all of those choices. -/
theorem uniform {x y : Row} {i : Int} {t : Nat} (l : t%2=1)
    (h : ∀ j>i,y j=x j) :
    run y (t+2) (i+↑t)=applyGate (mask x i t) (run y t (i+↑t)) (y (i-1)) (y (i-2)) := by
  let z := put x i (y i) (y (i-1)) (y (i-2))
  have d : ∀ j≥i-2,y j=z j := by
    intro j g
    unfold z put
    split
    · next e => rw [e]
    split
    · next e => rw [e]
    split
    · next e => rw [e]
    exact h _ (by omega)
  have a : run y (t+2) (i+↑t)=run z (t+2) (i+↑t) :=
    light_cone (fun j f _ => d j (by omega))
  have b : run y t (i+↑t)=run z t (i+↑t) := light_cone (fun j f _ => d j (by omega))
  rw [a,b]
  exact evaluated _ _ _ l _ _ _

end Rule30.Grid.Product
