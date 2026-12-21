import Rule30.GridRevisitMajorityTrailRotorRow

/-!
The test 010 is a single actual cell. The same test is computed again at every contact with the period-500 continuation. The timing is part of the physical output.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}


namespace Rotor
variable {p : Field.Pair.Bits} {q : Triple}
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

open Ripple (history)
open Field.Pair.Trio


def pilot := 0x3e28 + 0xf8bc62f18ba8 * 2^14
def early (q : Triple) := ((tripleCode q).take 30).reverse

theorem prefixTrace (h : Mark x n (tripleCode q)) :
    trace (steps x 30) n 30=early q := by
  have a : (early q).length=30 := by
    obtain ⟨H,X,Y⟩ := q
    cases H <;> cases X <;> cases Y <;> decide +kernel
  have b : Future x n ((early q).reverse ++ (tripleCode q).drop 30) := by
    simpa [early] using h.future
  have t := (Live.split b).1
  rw [At,a] at t
  exact t

theorem leading (z : Bool) (s : Tape) (i : Nat) (hi : i<62) :
    tape (feedback z) s i=pilot.testBit i := by
  have w (j : Fin 62) : tape (feedback z) empty j.val=pilot.testBit j.val := by
    cases z <;> decide +revert +kernel
  rw [Field.Pair.Prime.early _ _ empty _ (by rw [feedback_width];omega)]
  exact w ⟨i,hi⟩

theorem front (h : Mark x n (tripleCode q)) (d : drop x n=tape (feedback z) s)
    (i : Nat) (hi : i<62) :
    steps x 30 (n+i)=(Repeat.manyBits (early q) pilot).testBit i := by
  have a := congrFun (Repeat.before x n 30) i
  rw [prefixTrace h,d] at a
  rw [←Repeat.many_ok]
  exact a.trans (fillLocalMany (leading z s) _ _ hi)

theorem compare (h : Present x n i q) (d : drop x n=send z s) :
    steps x (12*i+30) (n+15)=guard q := by
  have a : drop (steps x (12*i)) n=tape (feedback z) (fillTrace (stack i) (reserve 28 s)) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,d,send,(feedbackPanel q z).shift]
  rw [steps_add,front h.mark a _ (by decide)]
  obtain ⟨H,X,Y⟩ := q
  cases H <;> cases X <;> cases Y <;> decide +kernel

theorem reporter (q : Triple) (v : List Command) (k : Nat) :
    let b:=guard (stateAfter q v)
    let i:=3+pulses q v + k*b.toNat
    let t:=duration v+336*k+(12*i+30)
    Rule30.run (board q v) t (↑t-↑(500*k+15:Nat))=b := by
  obtain ⟨h,r,d⟩ := allTime q v k
  have a : drop (observe q v (duration v+336*k)) (cut (bootList q ++ v)+500*k)=
      send false stock := by rw [d,send,paid _ stable];exact expose
  have f := compare h a
  rw [observed,←steps_add,Nat.add_assoc 8,r,←ray] at f
  dsimp only [board]
  exact Eq.trans (congrArg (Rule30.run _ _) (by omega)) f

end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
