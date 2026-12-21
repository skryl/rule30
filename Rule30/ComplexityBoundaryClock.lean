import Rule30.ComplexityBoundary

/-!
For the twelve-tick Q clock, the required observation grows only
linearly in strip width. No restriction on the phase at the second
boundary or on the earlier preparation signal is needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace Field.Lift.Border
open Window
variable {a : Ray} {x : Tape} {w d s l : Nat}

theorem base (x : Tape) (w : Nat) : send x clock w=ray x w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [send,ray,ih]

theorem laterWord (a : Ray) (t d k : Nat) :
    word (fun i => a (i+d)) t k=word a (t+d) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [word,word,ih,show t+k+d=t+d+k by omega]

theorem lock (e : ∀i<47*w+22,send x clock w i=clock (i+d)) :
    ∀i,send x clock w i=clock (i+d) := by
  rw [base] at e ⊢
  have r := Proof.verified
  have m : Span Proof.data.back (ray x w) 0 (47*w) := by
    intro t lo hi
    have v : ∀i,0≤i → i<0+(47*w+22) → ray x w i=(fun j => clock (j+d)) i :=
      fun i _ h => e i (by omega)
    rw [equalWords v lo (by omega),laterWord]
    exact startAt r.arrival _
  have c := (inside r x w m w (by omega)).1
  exact infinite _ _ c initial (by decide) (fun i h => e i (by omega))

theorem linear (g : Lag x a w d s) (pos : 0<d) (t : 47*w+22≤s)
    (e : Same a clock (47*w+22+d)) : Same a clock (s+d) :=
  forced g pos (fun j v => e j (by omega)) (lock (transmit g t e))

theorem limit (g : Lag x a w d s) (pos : 0<d) (e : Same a clock l)
    (h : a l≠clock l) (t : l<s+d) : l<47*w+22+d := by
  by_cases b : l<47*w+22+d
  · exact b
  have y := linear g pos (by omega) (fun j v => e j (by omega))
  exact False.elim (h (y l t))

end Field.Lift.Border
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
