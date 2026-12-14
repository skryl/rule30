import Rule30.ForwardReachWave

/-!
A reversed finite cone with four free high rays. A single natural
can contain all sixteen cones. Only bits with a complete causal
past in their own cone are read back.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall
set_option exponentiation.threshold 5000

def lower (w : Nat) := w ^^^ ((w >>> 1) ||| (w >>> 2))

def evolve (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => lower (evolve w n)

/-- Bit zero is ray d, bit one ray d−1, and so on. -/
def Cone (x : Tape) (d w len : Nat) := ∀ i<len, x (d-i)=w.testBit i

variable {x y : Tape} {d w len : Nat}

theorem Cone.step (h : Cone x d w len) (lim : len≤d+1) :
    Cone (push x) d (lower w) (len-2) := by
  intro i a
  rw [lower,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    ←h i (by omega),←h (1+i) (by omega),←h (2+i) (by omega)]
  rw [show d-i=d-(2+i)+2 by omega,show d-(1+i)=d-(2+i)+1 by omega,push]

theorem Cone.time (h : Cone x d w len) (lim : len≤d+1) (n : Nat) :
    Cone (steps x n) d (evolve w n) (len-2*n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [steps,evolve,show len-2*(n+1)=len-2*n-2 by omega]
    exact ih.step (by omega)

theorem Cone.subst (h : Cone x d w len) (s : Through y x d) : Cone y d w len :=
  fun i a => (s _ (by omega)).trans (h i a)

/-- Copy a prefix into 16 lanes with arbitrary four-bit operands. -/
def lane (w j : Nat) := ((w &&& (2^4260-1)) <<< 4) ||| j

def stack (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (stack w k <<< 4264) ||| lane w k

def batch (w : Nat) := stack w 16

def extract (w : Nat) (j : Fin 16) := w >>> (4264*(15-j.val))

theorem lane_high (w j i : Nat) (a : j<16) (b : 4264≤i) :
    (lane w j).testBit i=false := by
  have big : 16≤2^i :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤i)
  rw [lane,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_lt_two_pow (by omega : j<2^i),decide_eq_false (by omega : ¬i-4<4260)]
  simp

theorem stack_bit (w n j i : Nat) (a : j<n) (b : n≤16) (c : i<4264) :
    (stack w n).testBit (4264*(n-1-j)+i)=(lane w j).testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases p : j=n
    · subst j
      simp [stack,Nat.testBit_or,Nat.testBit_shiftLeft,show ¬i≥4264 by omega]
    have e : 4264*(n+1-1-j)+i≥4264 := by omega
    rw [stack,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true e,
      lane_high _ _ _ (by omega) e,show 4264*(n+1-1-j)+i-4264=4264*(n-1-j)+i by omega]
    simpa using ih (by omega) (by omega)

theorem replica (w : Nat) (j : Fin 16) (i : Nat) (c : i<4264) :
    (extract (batch w) j).testBit i=(lane w j.val).testBit i := by
  rw [extract,Nat.testBit_shiftRight]
  exact stack_bit w 16 j i j.isLt (Nat.le_refl _) c

theorem extract_lower (w : Nat) (j : Fin 16) :
    lower (extract w j)=extract (lower w) j := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lower,extract,Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_or]
  rw [show 4264*(15-j.val)+(1+i)=1+(4264*(15-j.val)+i) by omega,
    show 4264*(15-j.val)+(2+i)=2+(4264*(15-j.val)+i) by omega]

theorem extract_evolve (w : Nat) (j : Fin 16) (n : Nat) :
    evolve (extract w j) n=extract (evolve w n) j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve,ih,evolve,extract_lower]

/-- The four literal rays following d. -/
structure Cells where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def Cells.index (v : Cells) : Fin 16 :=
  ⟨8*v.a.toNat+4*v.b.toNat+2*v.c.toNat+v.d.toNat,by
    rcases v with ⟨a,b,c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;> decide⟩

def bits (w : Nat) : Cells := ⟨w.testBit 3,w.testBit 2,w.testBit 1,w.testBit 0⟩

def cells (x : Tape) (d : Nat) : Cells := ⟨x (d+1),x (d+2),x (d+3),x (d+4)⟩

def sample (w : Nat) (j : Fin 16) (t : Nat) := bits (extract (evolve (batch w) t) j)

theorem decode (v : Cells) : bits v.index.val=v := by
  rcases v with ⟨a,b,c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> rfl

theorem cells_same (s : Through x y (d+4)) : cells x d=cells y d := by
  rw [cells,cells,s (d+1) (by omega),s (d+2) (by omega),s (d+3) (by omega),
    s (d+4) (by omega)]

theorem index_bit (x : Tape) (d i : Nat) (hi : i<4) :
    x (d+4-i)=(cells x d).index.val.testBit i := by
  have h := decode (cells x d)
  match i with
  | 0 => exact (congrArg Cells.d h).symm
  | 1 => exact (congrArg Cells.c h).symm
  | 2 => exact (congrArg Cells.b h).symm
  | 3 => exact (congrArg Cells.a h).symm

theorem Cone.with_cells (h : Cone x d w len) (l : len≤4260) :
    Cone x (d+4) (extract (batch w) (cells x d).index) (len+4) := by
  intro i a
  rw [replica w _ _ (by omega),lane,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases g : i<4
  · simp [show ¬i≥4 by omega,index_bit x d i g]
  have big : 16≤2^i :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤i)
  have b := (cells x d).index.isLt
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_lt_two_pow (by omega : (cells x d).index.val<2^i),
    decide_eq_true (by omega : i≥4),decide_eq_true (by omega : i-4<4260),
    show d+4-i=d-(i-4) by omega,h (i-4) (by omega)]
  simp

theorem Cone.observe (h : Cone x d w len) (l : len≤4260) (lim : len≤d+1)
    (t : Nat) (u : 2*t≤len) : cells (steps x t) d=sample w (cells x d).index t := by
  have e := (h.with_cells l).time (by omega) t
  rw [extract_evolve] at e
  rw [sample,bits,cells]
  congr 1
  · exact e 3 (by omega)
  · exact e 2 (by omega)
  · exact e 1 (by omega)
  · exact e 0 (by omega)

end Rule30.ForwardReach
