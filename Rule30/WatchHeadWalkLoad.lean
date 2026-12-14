import Rule30.WatchHeadWalkTurn

/-!
Inputs and recurrence. Any finite pattern of independent primary
records is available. In particular one can load any two amounts
in positions of alternating orientation. Arbitrarily many leading
empty digits can carry a high marker without changing either amount.
-/
namespace Rule30.HeadWalk

def put (n : Nat) (v : Bool) :=
  4*n + if v == decide (n%2=0) then 3 else 0

def reserve : Nat → Nat
  | 0 => 2
  | h+1 => 4*reserve h

def load (x y h : Nat) : Nat → Nat
  | 0 => reserve h
  | w+1 => put (put (load x y h w) (decide (w<y))) (decide (w<x))

def start (x y h : Nat) := load x y h (x+y)

def fill (h : Nat) : List Bool → Nat
  | [] => reserve h
  | v::vs => put (fill h vs) v

theorem put_div (n : Nat) (v : Bool) : put n v/4=n := by
  unfold put;split <;> omega

theorem large (n : Nat) (v : Bool) : 4*n≤put n v := by
  unfold put;omega

theorem put_bit (m : Layout) (i n : Nat) (v b : Bool) :
    cell m i (put n v) b=(v && (b == owner i)) := by
  unfold cell path put
  rcases (show n%2=0 ∨ n%2=1 by omega) with e|e
  · rw [e]
    cases v <;> simp only [decide_true,Bool.true_beq,Bool.false_beq,Bool.not_true,
      if_true,Bool.false_eq_true,if_false,show 4*n+0=4*n by omega,
      show 4*n%8=0 by omega,show (4*n+3)%8=3 by omega] <;>
      cases b <;> cases owner i <;> decide
  rw [e]
  cases v <;> simp only [show decide (1=0)=false by decide,Bool.true_beq,
    Bool.false_beq,Bool.not_false,if_true,Bool.false_eq_true,if_false,
    show 4*n+0=4*n by omega,show 4*n%8=4 by omega,show (4*n+3)%8=7 by omega] <;>
    cases b <;> cases owner i <;> decide

theorem pattern (m : Layout) (h : Nat) (vs : List Bool) (i k : Nat) (v b : Bool)
    (a : vs[k]?=some v) :
    bit m i (fill h vs) k b=(v && (b == owner (i+k))) := by
  induction vs generalizing k i with
  | nil => simp at a
  | cons w ws ih =>
    cases k with
    | zero =>
      simp at a
      rw [fill,bit_zero,put_bit,a,Nat.add_zero]
    | succ k =>
      rw [fill,bit_next,put_div,ih (i+1) k (by simpa using a),
        show i+1+k=i+(k+1) by omega]

theorem marker (h : Nat) : reserve h%2=0 ∧ h+1<reserve h := by
  induction h with
  | zero => decide
  | succ h ih => rw [reserve];omega

theorem empty (m : Layout) (h i : Nat) (b : Bool) :
    total m i (reserve h) b=0 := by
  induction h generalizing i with
  | zero => rw [reserve,sum,show 2/4=0 by decide,total,if_pos rfl];rfl
  | succ h ih =>
    have := (marker h).1
    rw [reserve,sum,show 4*reserve h/4=reserve h by omega,ih]
    unfold cell path
    rw [show 4*reserve h%8=0 by omega];rfl

theorem loaded (m : Layout) (x y h w i : Nat) (e : i%2=0) (b : Bool) :
    total m i (load x y h w) b=min w (if b then y else x) := by
  induction w generalizing i with
  | zero => rw [load,empty];omega
  | succ w ih =>
    rw [load,sum,put_bit,put_div,sum,put_bit,put_div,ih _ (by omega)]
    rw [owner,e,owner,show (i+1)%2=1 by omega]
    cases b
    · by_cases a : w<x <;> simp [a] <;> omega
    by_cases a : w<y <;> simp [a] <;> omega

theorem far (x y h w : Nat) : h<load x y h w := by
  induction w with
  | zero => rw [load];have := (marker h).2;omega
  | succ w ih =>
    rw [load]
    have a := large (load x y h w) (decide (w<y))
    have b := large (put (load x y h w) (decide (w<y))) (decide (w<x))
    omega

theorem pair (m : Layout) (x y h : Nat) :
    h<start x y h ∧ amount m (start x y h) false=x ∧ amount m (start x y h) true=y := by
  refine ⟨far _ _ _ _,?_,?_⟩ <;> rw [start,amount,loaded _ _ _ _ _ _ (by decide)]
  · simp
  simp

end Rule30.HeadWalk
