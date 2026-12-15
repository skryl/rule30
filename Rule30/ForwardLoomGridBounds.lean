import Rule30.ForwardLoomGridOrder

/-! All rates at a fixed size are within a factor of four.
The aperture dates increase strictly with the first operand. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue (launch body limit)
open Rotor.Front.Pair.Compass.Pulse (Word)

theorem half (w : Word) : 2^(3*w.length)≤2*body w+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [body,List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 by decide]
    omega

theorem compare {w v : Word} (h : w.length=v.length) : launch 0 w≤2*launch 0 v := by
  apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range _ _).2
  rw [limit,h,Nat.zero_add,Rotor.Front.Pair.Compass.Queue.formula,Nat.pow_zero,Nat.one_mul]
  have := half v;omega

variable (n : Nat) {i j : Nat}

theorem near (h : i≤n) : adjust n i≤2*mass n ∧ mass n≤2*adjust n i := by
  have l : diag n i≤2*refStart n i := compare ((lengthIn n h h).trans (lengthBlank n h).symm)
  have r : refStart n i≤2*diag n i := compare ((lengthBlank n h).trans (lengthIn n h h).symm)
  have a := Nat.mul_le_mul_left (portion n i) l
  have b := Nat.mul_le_mul_left (portion n i) r
  rw [Nat.mul_left_comm (portion n i),complete n h] at a b
  exact ⟨b,a⟩

theorem ratio (h : i≤n) (l : j≤n) : rate n i≤4*rate n j := by
  rw [multiplier n h,multiplier n l,Nat.mul_left_comm 4]
  apply Nat.mul_le_mul_left
  have := near n h;have := near n l;omega

theorem positive (i : Nat) : 0<rate n i := by unfold rate Lens.factor;omega

theorem faster (h : i≤n) (l : j≤n) {d t : Nat} (a : 4*d<t) :
    16*rate n i*d<16*rate n j*t := by
  have b := Nat.mul_le_mul_right d (ratio n h l)
  rw [Nat.mul_assoc 4,Nat.mul_left_comm 4] at b
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_left a (positive n j))) (by decide)

theorem runway (i : Nat) {w : Word} (e : w.length=size n) :
    8*launch 0 w≤2^(3*index n i) := by
  have r := (Rotor.Front.Pair.Compass.Queue.range 0 w).2
  rw [limit,e,Nat.zero_add] at r
  apply Nat.le_trans (Nat.mul_le_mul_left 8 r)
  rw [show 8=2^3 from rfl,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (have := margin n i;by omega)

theorem command (b : i<j) : index n i<index n j := by
  have := jump b;have := pos i;have := pos n;unfold index;omega

theorem ordered (l : j≤n) (b : i<j) : ticks n i<ticks n j := by
  have h : i≤n := by omega
  rw [timing n h,timing n l]
  apply faster n h l
  have a : 8*diag n j≤2^(3*index n j) := runway n j (lengthIn n l l)
  have p : 8*2^(3*index n i)≤2^(3*index n j) := by
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (have := command n b;by omega)
  have := Nat.two_pow_pos (3*index n i)
  have := arrival n h;have := arrival n l
  omega

theorem different (l : j≤n) (b : i<j) : report n i<report n j := by
  have := ordered n l b;unfold report Spark.miss;omega

end Rule30.ForwardLoom.Grid
