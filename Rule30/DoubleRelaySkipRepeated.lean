import Rule30.DoubleRelaySkipChain

/-!
Unboundedly many distinct writes on one initial board. Each
individual intervention gives a full alternate source continuation
from the next opening and reverses the actual column detector.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At Tape site)
open Fixed (Bits)

def perturb (m : Nat) (x : Row) (ys : Bits) (t : Nat) :=
  Recurrent.toggle (run x (t-2)) (target m ys)

structure Point (m : Nat) (x : Row) (ys : Bits) (t : Nat) (q : Bool) (d : Nat) (r : Bool) : Prop where
  enough : 2≤t
  sign : run x (t-2) (target m ys)=q
  ordinary : run x t (address m ys)=q
  forced : run (perturb m x ys t) 2 (address m ys)=(!q)
  branch : Fork m ys (run x t) (run (perturb m x ys t) 2) q
  detector : Window.History x (t-2) (target m ys) r d

variable {m t : Nat} {x : Row} {q r : Bool} {ys : Bits} {vs : Tape}

theorem point (e : Frame.Peak ys) (a : At m x vs r)
    (h : At m (run x t) (tape (route (true::ys))) q) :
    Point m x ys (t+duration ys.tail) (!q) (Wire.time m vs.length) (outcome ys (!(!q))) := by
  cases ys with
  | nil => exact False.elim (e.nonempty rfl)
  | cons c bs =>
    have g := write e h
    have z := writeHistory e a h
    have l := lastTime true c bs
    have v : t+duration bs-2=t+lastTick true c bs+141 := by omega
    constructor
    · rw [List.tail_cons];omega
    · rw [List.tail_cons,v,Nat.add_assoc,run_add]
      exact g.1
    · rw [List.tail_cons,run_add]
      exact g.2.2.2.2.ordinary.ready.bit
    · rw [List.tail_cons,perturb,v,Nat.add_assoc,run_add]
      exact g.2.2.2.2.altered.ready.bit
    · rw [List.tail_cons,run_add,perturb,v,Nat.add_assoc,run_add]
      exact g.2.2.2.2
    rw [List.tail_cons,v]
    exact z

theorem repeated (xs : Bits) (k i : Nat) (h : i<k) :
    let m := digits xs (ones k)
    let x := encoder.row (Pair.pack xs (ones k))
    let t := epoch xs k (i+1)
    let q := Layout.flip (Pair.low (value xs)) (i+1)
    epoch xs k i+143≤t ∧
    Point m x (ones (k-i-1)) t q (time xs (ones k)) (!verdict xs (ones k)) := by
  have a := ready xs (ones k)
  have v := openAt xs k i (by omega)
  rw [show k-i=k-i-1+1 by omega,nextOnes] at v
  have z := point (peak _) a v
  have l : epoch xs k i+duration (ones (k-i-1)).tail=epoch xs k (i+1) := by
    rw [epoch,epoch,visitNext h,Nat.add_assoc]
  rw [l,exactSize,invert] at z
  have b := z.branch.ordinary.ready
  have w := (synchronized a b).2
  rw [resultBit,(strand _ _).2,z.branch.ordinary.stage.update] at w
  dsimp only
  rw [row,Clock.alternate,Wire.flipNot]
  refine ⟨?_,?_⟩
  · rw [←l]
    have p := Nat.two_pow_pos (ones (k-i-1)).tail.length
    unfold duration
    omega
  rw [←w]
  exact z

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
