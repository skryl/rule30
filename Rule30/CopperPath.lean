import Rule30.CopperBarrier

/-! Read guaranteed bits of either sort of checked Canal path
at any intermediate tick. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d : Int} {T : Nat}

def stage : Stage → List Stage → Nat → Stage
  | s,_,0 => s
  | _,[],_+1 => start
  | _,s::ss,n+1 => stage s ss n

theorem atStage {s : Stage} {ss : List Stage} {p : Nat}
    (h : Lower x d p) (a : s.holds x d) (w : Coupler.silence p s ss=true ∨ check p s ss=true)
    (l : T≤ss.length) : (stage s ss T).holds (run x T) d := by
  induction T generalizing x s ss p with
  | zero => rw [stage];exact a
  | succ T ih =>
    cases ss with
    | nil => simp at l
    | cons t ts =>
      rw [Coupler.silence,check,Bool.and_eq_true,Bool.and_eq_true,←and_or_left] at w
      obtain ⟨_,u,f⟩ := Stage.advance h a w.1
      rw [stage,show T+1=1+T by omega,run_add]
      exact ih u f w.2 (by simp at l;exact l)

theorem forcedBit {s : Stage} (w : s.holds x d) (z : s.bits<2^s.fixed)
    {i : Nat} (q : i<s.fixed) : s.bits.testBit i=x (d+1+↑i) := by
  obtain ⟨v,_,u⟩ := w
  have c := u i (by unfold Stage.width;omega)
  rw [Stage.val,Nat.add_comm,Nat.testBit_two_pow_mul_add _ z,if_pos q] at c
  exact c

end Rule30.Copper
