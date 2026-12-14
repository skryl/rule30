import Rule30.ForwardQueueDelay

/-!
One absolute site for both halting conventions of the original Queue.
The observer uses two stationary samples per address through the
trial bound, together with calibration signs and unbounded clocks.
The times below bound the samples needed to read an actual physical
pop at the corresponding head address.
-/
namespace Rule30.ForwardQueue
open Rotor.Front.Pair.Compass
open Queue (panel code skip)
open Pulse (Word)
open CTS (Program initial next)

theorem timing (p : Program) (j : Nat) :
    (wire p 0).tick j < 2*((panel p).P*2^j) := by
  let q := panel p
  have u := (q.e.bounds (q.i+j)).2
  have t : q.e.spacing (q.i+j)=q.P*2^j := by
    rw [Tally.Board.P,HeadContact.Train.spacing,HeadContact.Train.spacing,
      Nat.pow_add,Nat.mul_assoc]
  rw [t] at u
  have s : q.e.site=0 := rfl
  change ((0:Int)-q.tap j).toNat<2*(q.P*2^j)
  rw [Tally.Board.tap,HeadContact.Train.ray,s]
  omega

theorem response (p : Program) (j e : Nat) (b : Bool) :
    let d := if b then j+1 else j+2
    (wire p 0).tick d < 4*((panel p).P*(e+skip j b)) := by
  have g := timing p (if b then j+1 else j+2)
  cases b <;>
    simp only [if_pos,if_neg,Bool.false_eq_true,not_false_eq_true,skip,Nat.pow_succ,
      Nat.mul_two,Nat.mul_add] at g ⊢ <;> omega

/-- The sign at depth j is a single bit of an ordinary reference
orbit starting from the fixed program header. -/
theorem reference (p : Program) (e j : Nat) :
    let q := panel p
    let d := q.P*opposite e j+1
    let t := date q 0 j
    calibration q 0 e j=run q.e.seed (d+t) d ∧ d+t<4*(q.P*2^j) := by
  let q := panel p
  let d := q.P*opposite e j+1
  let t := date q 0 j
  have w := congrFun (Ruler.add q.e.seed d t) (-(t:Int))
  unfold Ruler.frame at w
  rw [show -(t:Int)+↑(d+t:Nat)=d by omega,show -(t:Int)+↑t=0 by omega] at w
  refine ⟨?_,?_⟩
  · change run (q.stream (opposite e j)) t 0 = _
    rw [q.fromSeed]
    exact w.symm
  have h := Nat.mul_lt_mul_of_pos_left (phase e j).1 (q.e.positive q.i)
  change q.P*opposite e j<q.P*2^(j+1) at h
  rw [Nat.pow_succ,←Nat.mul_assoc] at h
  have a : t<2*(q.P*2^j) := timing p j
  change d+t<4*(q.P*2^j)
  unfold d
  omega

/-- Only the pairs at depths 3i+1 and 3i+2 are needed. This states
both their sufficiency and the finite source-step interpretation. -/
theorem sparse (p : Program) (w : Word) (m : Option Nat) (n : Nat) (s : Sensor)
    (g : Evidence (wire p 0) (capture p 0 w) s n) :
    (wire p 0).trial s m n=true ↔ Within m (initial p w) n := by
  rw [←g.trial,trial (atZero p)]

theorem stationary (p : Program) (w : Word) :
    Halts next CTS.halted (initial p w) ↔
      ∃ t, (wire p 0).listen (column ((code p).row w) 0) none t=true :=
  observed (atZero p) w none

theorem designated (p : Plan.Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ t, (wire p.prog 0).listen (column ((code p.prog).row w) 0) (some p.mark.val) t=true := by
  change _ ↔ ∃ t, (wire p.prog 0).listen (capture p.prog 0 w) (some p.mark.val) t=true
  rw [←observed (atZero p.prog) w (some p.mark.val)]
  constructor
  · rintro ⟨n,g,h⟩
    exact ⟨n,congrArg Fin.val g,h⟩
  rintro ⟨n,g,h⟩
  exact ⟨n,Fin.ext g,h⟩

end Rule30.ForwardQueue
