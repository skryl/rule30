import Rule30.CompassQueueMaskEdge

/-!
A mask selects literal copies of an input block among same-sized
blocks of zeros. It changes a launch difference by multiplication
by exactly the digit step of the mask.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask
open Pulse (Word)

def blanks (n : Nat) := List.replicate n false

def tape (w : Word) : Word → Word
  | [] => []
  | b::u => (if b then w else blanks w.length)++tape w u

theorem size (w u : Word) : (tape w u).length=w.length*u.length := by
  induction u with
  | nil => simp [tape]
  | cons b u ih =>
    cases b <;> simp [tape,blanks,ih,Nat.mul_succ,Nat.add_comm]

theorem positive {Q : Nat} (a : 0<Q) (w : Word) : 0<weight Q w ↔ true∈w := by
  induction w with
  | nil => simp [weight]
  | cons b w ih =>
    cases b with
    | true => simp [weight];omega
    | false =>
      simp only [weight,Bool.toNat_false,Nat.zero_add,List.mem_cons,Bool.true_eq_false,
        false_or]
      rw [←ih]
      exact ⟨fun h => Nat.pos_of_mul_pos_left h,fun h => Nat.mul_pos a h⟩

theorem factor (w u : Word) :
    weight 8 (tape w u)=weight 8 w*weight (8^w.length) u := by
  induction u with
  | nil => simp [weight,tape]
  | cons b u ih =>
    rw [tape,join,ih,weight,Nat.mul_add (weight 8 w),←Nat.mul_assoc (weight 8 w) (8^w.length),
      Nat.mul_comm (weight 8 w) (8^w.length),Nat.mul_assoc (8^w.length)]
    cases b <;> simp [blanks,zeros]

theorem fixed (w : Word) :
    body w=body (blanks w.length)+2*weight 8 w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold blanks at *
    rw [body,List.length_cons,List.replicate_succ,body,weight,ih,Bool.toNat_false]
    omega

theorem clocks (w u : Word) :
    launch 0 (tape w u)=launch 0 (blanks (w.length*u.length))+
      (2*weight 8 w)*weight (8^w.length) u := by
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,fixed (tape w u),
    size,factor,Nat.mul_assoc]
  omega

theorem present {w u : Word} (a : 0<weight (8^w.length) u) :
    true∈tape w u ↔ true∈w := by
  rw [←positive (Q:=8) (by decide),factor,←positive (Q:=8) (by decide) w]
  exact ⟨fun h => Nat.pos_of_mul_pos_right h,fun h => Nat.mul_pos h a⟩

def literal (w : Word) : Word := if w=[] then [false] else w

theorem count (w : Word) : (literal w).length=max 1 w.length := by
  cases w <;> simp [literal] <;> omega

theorem unchanged (w : Word) : true∈literal w ↔ true∈w := by
  cases w <;> simp [literal]

/-- All possible phase increments for a single block. -/
def steps : Nat → List Nat
  | 0 => [0]
  | n+1 => (steps n).flatMap (fun i => [8*i,8*i+2])

theorem included (w : Word) : 2*weight 8 w∈steps w.length := by
  induction w with
  | nil => simp [weight,steps]
  | cons b w ih =>
    rw [List.length_cons,steps]
    refine List.mem_flatMap.mpr ⟨_,ih,?_⟩
    cases b <;> simp [weight] <;> omega

theorem small {m i : Nat} (e : i∈steps m) : i<2*8^m := by
  induction m generalizing i with
  | zero => simp [steps] at e;omega
  | succ m ih =>
    rw [steps] at e
    obtain ⟨z,h,c⟩ := List.mem_flatMap.mp e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at c
    have := ih h
    rw [Nat.pow_succ]
    omega

theorem room (m : Nat) (p : 0<m) : 2≤8^m := by
  exact Nat.le_trans (by decide : 2≤8^1) (Nat.pow_le_pow_right (by decide) p)

theorem space (m h r : Nat) :
    (8^m)^h≤2^Degree.k (m*h) r := by
  rw [show (8:Nat)=2^3 from rfl,←Nat.pow_mul,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold Degree.k Degree.slot;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
