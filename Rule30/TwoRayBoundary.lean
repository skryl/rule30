import Rule30.TwoRayInput

/-!
An exact observational boundary for the stored-program compiler.
The first different carry digit gives the rightmost physical difference,
including all the unaddressed cells between rays, at *every* later tick.
-/
namespace Rule30.Two.Ray.Boundary
open Arithmetic Ruler Transit.Front
open Transit.Post (marker ray rays)

theorem reduce (n t : Nat) {j : Int} (l : ray n<j) :
    bank t j=bank (t%2^n) j := by
  have h := rays.right n (t%2^n) (t/2^n) l
  rw [Nat.one_mul,Nat.mod_add_div] at h
  exact h

theorem recover (n t : Nat) (w : Tape) (h : Agree n (raw (bank t)) w) :
    sync 0 w n=t%2^n := by
  apply rays.unique (Nat.mod_lt t (Nat.two_pow_pos n))
  intro j l
  rw [sample]
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add]
  exact (reduce n t (rays.earlier l)).symm.trans (h _ l)

theorem congruent (n t u : Nat) (h : Agree n (raw (bank t)) (raw (bank u))) :
    t%2^n=u%2^n := by
  rw [← recover n t _ h]
  exact recover n u _ (fun _ _ => rfl)

theorem frontier (n t u : Nat) (h : Agree n (raw (bank t)) (raw (bank u)))
    (d : raw (bank t) n≠raw (bank u) n) (k : Nat) :
    Rightmost (frame (bank t) k) (frame (bank u) k) (ray n) := by
  apply Ruler.front
  refine ⟨d,fun j l => ?_⟩
  rw [reduce n t l,reduce n u l,congruent n t u h]

end Rule30.Two.Ray.Boundary
