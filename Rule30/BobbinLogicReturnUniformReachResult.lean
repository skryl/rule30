import Rule30.BobbinLogicReturnUniformReachJoin

/-!
Unbounded sensitivity with one fixed input tile. For every desired
precision the controller works for all population sizes simultaneously.
The duration and controller may depend on the precision. No one finite
controller for all precisions is claimed.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
open Action (rep)
open Branch (jump weight sec)
open Energy (mass)
set_option Elab.async false

variable {w l c : Tape} {p : Digit} {k n : Nat}

theorem next (z : jump w≠0) (a : Nat) :
    turn (setup p l w c a) =
      let i := key p l w (phase a)
      setup (i+jump c) (leader p l w i) (group w i) (sec c i) (a/5) := by
  have z' := split (p:=p) (l:=l) (w:=w) (c:=c) (phase a) (a/5)
  rw [count] at z'
  dsimp only [leader]
  rw [invert z]
  exact z'

theorem unwrap (a b : Nat) (r : phase a=phase b)
    (t : (a/5)%5^k=(b/5)%5^k) : a % 5^(k+1) = b % 5^(k+1) := by
  have e (x : Nat) : x % 5^(k+1) = ((phase x).val + 5*((x/5)%5^k)) % (5*5^k) := by
    rw [Nat.pow_succ',←Nat.mul_mod_mul_left,Nat.add_mod_mod,count]
  rw [e a,e b,r,t]

theorem combine (z : jump w≠0)
    (g : ∀ i, Distinguish k n (i+jump c) (leader p l w i) (group w i) (sec c i)) :
    Distinguish (k+1) (n+1) p l w c := by
  intro a b e
  have h : (turn (setup p l w c a)).write =
      (turn (setup p l w c b)).write := e 1 (by omega)
  rw [coordinate,coordinate] at h
  have d := (show ∀ x y t : Digit,x+t=y+t → x=y by decide) _ _ _ h
  have r := congrArg (decodeKey p l w) d
  rw [invert z,invert z] at r
  have f := e.tail
  rw [next z,next z,r] at f
  exact unwrap _ _ r (g _ _ _ f)

theorem strong (k : Nat) : Strong k := by
  induction k with
  | zero => exact strong_zero
  | succ k ih =>
    intro p l w a z d m
    obtain ⟨n,c,e,q,b⟩ := join ih a z p l d m
    exact ⟨n+1,c,e,q,combine z (by rw [e];exact b)⟩

theorem fixed (k : Nat) (p : Digit) (l : Tape) (a : 0<mass w) (z : jump w≠0) :
    ∃ n c, ∀ x y,
      (∀ j, j≤n → probe p l w c x j = probe p l w c y j) →
        x % 5^k = y % 5^k := by
  simp only [raw]
  exact (strong k p l w a z 0 0).free

/-- The data may be just a run of one fixed absolute high position.
A high at phase four always leaves a productive first row. -/
theorem fours (k : Nat) (p : Digit) (l : Tape) :
    ∃ n c, ∀ x y,
      (∀ j, j≤n → probe p l [4] c x j = probe p l [4] c y j) →
        x % 5^k = y % 5^k := by
  simp only [raw]
  exact safe (p:=p) (l:=l) (w:=[4]) (strong k) (by decide)
    ((show ∀ i : Digit,0<mass (sec [4] i) by decide) _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
