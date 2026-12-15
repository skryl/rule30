import Rule30.TwoSixValveLearnResult

/-!
One anchor and the divider latches suffice between observations.
The next-bit update receives no time argument. Replacing the
final symbol by its complement suppresses a positive-time pulse.
-/
namespace Rule30.Two.Six.Valve.Learn
open Arithmetic (Tape)

def state (x : Tape) (w a t : Nat) : List Bool :=
  if w=0 then [] else x a::(watch (same x a) (w-1) t).1

def update : List Bool → Bool → List Bool × Bool
  | [], _ => ([],true)
  | b::xs, y =>
    let z := tick xs (y == b)
    (b::z.1,z.2)

theorem reset_eq (x : Tape) (a w : Nat) :
    state x w a 0=if w=0 then [] else x a::List.replicate (w-1) false := by
  unfold state
  split <;> rfl

theorem next_state (x : Tape) (w a t : Nat) :
    update (state x w a t) (x (a+t+1))=(state x w a (t+1),clock x w a (t+1)) := by
  by_cases z : w=0
  · simp [state,clock,z,update]
  simp only [state,clock,if_neg z,update,ring,watch,same]

theorem latches (x : Tape) (w a t : Nat) : (state x w a t).length=w := by
  by_cases z : w=0
  · simp [state,z]
  rw [state,if_neg z,List.length_cons,width];omega

theorem budget (x y z : Tape) (d w a b c i j k : Nat) :
    (state x d a i).length+(state y w b j).length+(state z (w-1) c k).length≤d+2*w := by
  rw [latches,latches,latches]
  omega

theorem symbol {x : Tape} {w a t : Nat} (h : 0<w) (g : clock x w a (t+1)=true) :
    x (a+t+1)=x a := by
  rw [clock,if_neg (by omega),ring,fired] at g
  exact beq_iff_eq.mp g.1

theorem suppressed {x y : Tape} {w a t : Nat} (h : 0<w) (g : clock x w a (t+1)=true)
    (same : y a=x a) (flip : y (a+t+1)≠x (a+t+1)) : clock y w a (t+1)=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  exact flip ((symbol h p).trans (same.trans (symbol h g).symm))

end Rule30.Two.Six.Valve.Learn
