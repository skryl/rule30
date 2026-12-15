import Rule30.CompassBellApertureFiveProgram

/-!
A single installation in which every physical input cell is a constant
or a signed literal. The answer is the stationary alarm on ordinary ticks.
-/
namespace Rule30.Watched.Control.Motion.Quint.Space

open Pulse.Five (Formula)
open Store
open Twelve.Guard (deadline countFor)

variable {α : Type}

def machine (f : Formula α) (v : α → Bool) := install (f.compile false) v
def row (f : Formula α) (v : α → Bool) := full (machine f v) (symbol 0) []
def report (f : Formula α) := contact (count f)+1

theorem layout (f : Formula α) (v : α → Bool) :
    width (machine f v)=travel (count f) ∧ time (machine f v)=elapsed (count f) :=
  shape _ _

theorem literal (f : Formula α) (j : Int) : Signed (fun v => row f v j) := by
  exact raw _ 0 j

theorem normal (f : Formula α) (v : α → Bool) :
    run (row f v) (contact (count f)) 2=f.eval v ∧
    if f.eval v then First (row f v) (report f) else ¬alarm.eventually (row f v) := by
  have t := program (f.compile false) v 0
  have u : ∀ q : Bool, answerBit (Formula.effect false q 0)=q := by decide +kernel
  rw [Formula.correct,u] at t
  exact t

theorem reaches (f : Formula α) (v : α → Bool) :
    alarm.eventually (row f v) ↔ f.eval v=true := by
  have t := (normal f v).2
  cases h : f.eval v <;> rw [h] at t
  · exact iff_of_false t (by decide)
  exact iff_of_true ⟨_,t.1⟩ rfl

def code (f : Formula α) (bindings : Code (α → Bool)) : Encoding :=
  let m := fun b => machine f (bindings b)
  FeedRail.encoding (fun b => origin (m b)) (fun b => extent (m b) [])
    (fun b => driver (m b) []) (fun _ => symbol 0)

theorem installed (f : Formula α) (bindings : Code (α → Bool)) (b : List Bool) :
    (code f bindings).row b=row f (bindings b) := by
  have even : time (machine f (bindings b))%2=0 := by rw [(layout _ _).2];unfold elapsed;omega
  exact programmed (fun w => machine f (bindings w)) (fun _ => symbol 0) (fun _ => []) b even

theorem alarm_iff (f : Formula Nat) (b : List Bool) :
    alarm.eventually ((code f valuation).row b) ↔ f.eval (valuation b)=true := by
  rw [installed,reaches]

def margin (n : Nat) := 155*(6*(elapsed n/10)+3*countFor (elapsed n)+9)

theorem aligned (f : Formula α) (v : α → Bool) (j : Nat) (hj : margin (count f)≤j) :
    row f v (-↑j)=Control.ground 0 j := by
  let m := machine f v
  have d : time m=elapsed (count f) := (layout f v).2
  have p := Motion.fixed (final_ground (time m) []) m (by unfold elapsed at d;omega)
  have b : width m+186*(time m/2)+(distance (time m)+spanFor (time m) [])=
      width m+distance (time m)+margin (count f) := by
    unfold spanFor margin
    rw [d,List.length_nil]
    have r (n : Nat) : 21^n%10=1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ];omega
    have v0 := r (count f)
    unfold elapsed
    omega
  rw [b] at p
  rw [row,full,load,start,←FeedRail.shifts]
  exact FeedRail.aligned p hj

theorem blank (f : Formula α) (v : α → Bool) (j : Nat)
    (hj : travel (count f)+distance (elapsed (count f))+113≤j) :
    row f v (↑j)=false := by
  rw [row,full,load,start,←FeedRail.shifts,FeedRail.shift,(layout f v).1,(layout f v).2,
    build,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show symbol 0 < 2^112 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega))

end Rule30.Watched.Control.Motion.Quint.Space
