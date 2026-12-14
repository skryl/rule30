import Rule30.Accumulator

/-!
A compiler for integer polynomials. A block preserves a trit, with
three timing corrections (0,z,-z). Conjugating by a swap permutes
the triple. Concatenating adds triples. A fixed-length choice of two
conjugates implements multiplication by a sign. This allows products
of arbitrary depth using only copies and swaps.

The compiler never evaluates a polynomial or counts input signs.
A scheduled zero test converts a squared delay to a standard trit.
-/
namespace Rule30.Polynomial
open Balance
open Weighted (Op Q act)
open Square (Effect weight)

def gain (z : Int) (q : Q) := if q = 0 then 0 else if q = 1 then z else -z

def Block (u : List Op) (n : Nat) (f : Q → Int) :=
  ∀ q, Effect u q q n (f q)

abbrev Balanced (u : List Op) (n : Nat) (z : Int) := Block u n (gain z)

def wrap (c : Op) (u : List Op) := ([c] ++ u) ++ [c]
def A := wrap 0
def B := wrap 1

variable {u v : List Op} {m n : Nat} {x y : Int} {f g : Q → Int}

theorem Block.concat (a : Block u m f) (b : Block v n g) :
    Block (u++v) (m+n) (fun q => f q+g q) :=
  fun q => (a q).thenDo (b q)

theorem Block.swap (a : Block u m f) (c : Op) (h : c = 0 ∨ c = 1) :
    Block (wrap c u) (m+2) (fun q => f (act c q)) := by
  have sw (q : Q) : Effect [c] q (act c q) 1 0 := by
    rcases h with rfl | rfl <;> constructor <;> decide +revert +kernel
  have inv : ∀ q, act c (act c q) = q := by
    rcases h with rfl | rfl <;> decide +kernel
  intro q
  have z := ((sw q).thenDo (a _)).thenDo (sw _)
  rw [inv,Int.zero_add,Int.add_zero,show 1+m+1=m+2 by omega] at z
  exact z

theorem Block.a (h : Block u m f) : Block (A u) (m+2) (fun q => f (act 0 q)) :=
  h.swap _ (.inl rfl)

theorem Block.b (h : Block u m f) : Block (B u) (m+2) (fun q => f (act 1 q)) :=
  h.swap _ (.inr rfl)

theorem Block.pad (h : Block u m f) : Block (A (A u)) (m+4) f := by
  have inv : ∀ q, act 0 (act 0 q) = q := by decide +kernel
  simpa only [inv] using h.a.a

theorem plus (h : Balanced u m x) (k : Balanced v n y) :
    Balanced (u++v) (m+n) (x+y) := by
  intro q
  have e : gain (x+y) q = gain x q + gain y q := by
    unfold gain
    split
    · omega
    split <;> omega
  rw [e]
  exact (h q).thenDo (k q)

theorem negative (h : Balanced u m x) : Balanced (B u) (m+2) (-x) := by
  have e : gain (-x) = fun q => gain x (act 1 q) := by
    funext q
    match q with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact Int.neg_neg x
  rw [Balanced,e]
  exact h.b

theorem empty : Balanced [] 0 0 := by
  intro q
  constructor <;> simp [gain,Weighted.cells,Square.finish,Square.duration]

def unit : List Op := [1,Weighted.plus,1,Weighted.minus,0,1]

theorem unit_ok : Balanced unit 6 1 := by
  intro q
  constructor <;> decide +revert +kernel

/-- The three alternatives have the same length. -/
def letter (u : List Op) : Sign → List Op
  | .pos => A u ++ A (B (A u))
  | .neg => A (B u) ++ B (A u)
  | .dot => A (A (u ++ B u)) ++ [0,0]

theorem letter_ok (h : Balanced u m x) (a : Sign) :
    Balanced (letter u a) (2*m+8) (weight a*x) := by
  cases a with
  | pos =>
    have z := h.a.concat h.a.b.a
    have e : (fun q => gain x (act 0 q)+gain x (act 0 (act 1 (act 0 q)))) =
        gain (weight .pos*x) := by
      rw [weight,Int.one_mul]
      funext q
      match q with
      | 0 => change x + -x = 0; omega
      | 1 => change 0+x=x; omega
      | 2 => change -x+0 = -x; omega
    rw [e,show m+2+(m+2+2+2)=2*m+8 by omega] at z
    exact z
  | neg =>
    have z := h.b.a.concat h.a.b
    have e : (fun q => gain x (act 1 (act 0 q))+gain x (act 0 (act 1 q))) =
        gain (weight .neg*x) := by
      rw [weight,Int.neg_mul,Int.one_mul]
      funext q
      match q with
      | 0 => change -x+x=0; omega
      | 1 => change 0 + -x = -x; omega
      | 2 => change x+0 = - -x; omega
    rw [e,show m+2+2+(m+2+2)=2*m+8 by omega] at z
    exact z
  | dot =>
    have z := plus h (negative h)
    rw [show m+(m+2)=2*m+2 by omega,show x + -x = 0 by omega] at z
    rw [weight,Int.zero_mul]
    have k := z.pad
    have p : Balanced [0,0] 2 0 := by intro q; constructor <;> decide +revert +kernel
    have out := plus k p
    rw [Int.add_zero] at out
    exact out

def times (w : List Sign) (u : List Op) := w.flatMap (letter u)

theorem times_ok (h : Balanced u m x) (w : List Sign) :
    Balanced (times w u) (w.length*(2*m+8)) (height w*x) := by
  induction w with
  | nil => simpa [height,times] using empty
  | cons a w ih =>
    have e : height (a::w) = weight a+height w := by
      cases a <;> simp [height,weight,List.count_cons] <;> omega
    rw [e,Int.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact plus (letter_ok h a) ih

inductive Expr
  | one
  | var (i : Nat)
  | neg (p : Expr)
  | add (p q : Expr)
  | mul (p q : Expr)
  deriving Repr

abbrev Inputs := Nat → List Sign

def eval (w : Inputs) : Expr → Int
  | .one => 1
  | .var i => height (w i)
  | .neg p => -eval w p
  | .add p q => eval w p + eval w q
  | .mul p q => eval w p * eval w q

def cost (lengths : Nat → Nat) : Expr → Nat → Nat
  | .one, n => n
  | .var i, n => lengths i * (2*n+8)
  | .neg p, n => cost lengths p n + 2
  | .add p q, n => cost lengths p n + cost lengths q n
  | .mul p q, n => cost lengths p (cost lengths q n)

def scale (w : Inputs) : Expr → List Op → List Op
  | .one, u => u
  | .var i, u => times (w i) u
  | .neg p, u => B (scale w p u)
  | .add p q, u => scale w p u ++ scale w q u
  | .mul p q, u => scale w p (scale w q u)

def lengths (w : Inputs) (i : Nat) := (w i).length

theorem scale_ok (w : Inputs) (e : Expr) (h : Balanced u n x) :
    Balanced (scale w e u) (cost (lengths w) e n) (eval w e*x) := by
  induction e generalizing u n x with
  | one => simpa [scale,cost,eval] using h
  | var i => exact times_ok h (w i)
  | neg p ih =>
    rw [eval,Int.neg_mul]
    exact negative (ih h)
  | add p q left right =>
    rw [eval,Int.add_mul]
    exact plus (left h) (right h)
  | mul p q left right =>
    rw [eval,Int.mul_assoc]
    exact left (right h)

def program (w : Inputs) (e : Expr) := scale w e unit
def size (w : Inputs) (e : Expr) := cost (lengths w) e 6

theorem compiled (w : Inputs) (e : Expr) :
    Balanced (program w e) (size w e) (eval w e) := by
  have h := scale_ok w e unit_ok
  rw [Int.mul_one] at h
  exact h

theorem effect (w : Inputs) (e : Expr) :
    Effect (program w e) 1 1 (size w e) (eval w e) := compiled w e 1

def squared (e : Expr) := Expr.mul e e
def square (w : Inputs) (e : Expr) := program w (squared e)
def test (w : Inputs) (e : Expr) (v : List Channel.Token) :=
  ZeroTest.encode (square w e) v
def poll (w : Inputs) (e : Expr) := Countdown.tick (ZeroTest.slot (size w (squared e)))

theorem square_ok (w : Inputs) (e : Expr) :
    Balanced (square w e) (size w (squared e)) (eval w e * eval w e) := compiled w (squared e)

theorem nonneg (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  have n : 0 ≤ -z := by omega
  simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg n n

theorem zero (z : Int) : z*z = 0 ↔ z = 0 := by simp [Int.mul_eq_zero]

theorem finite (w : Inputs) (e : Expr) (v : List Channel.Token) :
    let n := size w (squared e)
    (∀ i < -(↑(Channel.span v):Int)-24, test w e v i = false) ∧
    ∀ i ≥ (83:Int)+↑(326*(3*n+1)+20*ZeroTest.padding n), test w e v i = false :=
  ZeroTest.finite (effect w (squared e)) v

/-- Every integer polynomial, with input variables encoded in signed
unary. The result is physically adjacent to an arbitrary continuation.
Its position and time depend only on the expression and input lengths. -/
theorem decide_zero (w : Inputs) (e : Expr) (v : List Channel.Token) :
    let t := poll w e
    Channel.Ready (run (test w e v) t) (↑t)
      (CountRail.reg (if eval w e = 0 then 0 else 1)) v := by
  have h : Effect (square w e) 1 1 (size w (squared e)) (eval w e * eval w e) :=
    square_ok w e 1
  simpa only [ZeroTest.bit,zero] using ZeroTest.zero h (nonneg _) v

/-- The test itself is a single physical bit. -/
theorem probe (w : Inputs) (e : Expr) (v : List Channel.Token) :
    let t := poll w e
    run (test w e v) t (↑t+8) = false ↔ eval w e = 0 := by
  have hit := ((decide_zero w e v).reg 8 (by change 8 < 16; decide)).symm
  dsimp only
  rw [show (8:Int) = ↑(8:Nat) from rfl,hit]
  by_cases h : eval w e = 0
  · rw [if_pos h]
    exact iff_of_true (by rfl) h
  rw [if_neg h]
  exact iff_of_false (by decide) h

end Rule30.Polynomial
