import Rule30.DoubleRelayLoopSwitch

/-!
A balanced pay can reroute all later copy/doubling rounds. There are
two such opportunities on each odd normalization sweep. They can be
used independently, in strictly increasing physical time. The screen
and the original unary rails need no updates.
-/
namespace Rule30.Two.Loop
open Choice (center)
open Choice.Index (tag)
open Feedback.Wall

def fork (x y q : Nat) (g late f : Bool) :=
  change (run (install x y g) (1040*pass x y (mid q late))) q late (padding x y) f

theorem target_left (q : Nat) (late : Bool) :
    (target q late).left=base (2*q+1)+q+(if late then 0 else 2*q+1) := by
  cases late <;> simp only [target,Stage.left,if_true,Bool.false_eq_true,if_false,
    show q+q+1=2*q+1 by omega] <;> omega

theorem decisive (x y q : Nat) (g late f : Bool) (l : 2*q+2≤gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let u := decide (y<x) ^^ f
    let z := fork x y q g late f
    let a := target q late
    current z b=some ⟨label late u,q,q⟩ ∧
    current (run z 516) b=some (a.source u) ∧
    (∀ w≤2*q, let t := 516+(1040*(a.left-base (w+1))+4)
              let c := center (base (w+1)) (padding x y)
              current (run z t) b=some (config .branch u (w+1) 0) ∧
              run z t (c+72)=u ∧ run z t (c+74)=u) ∧
    (detector.eventually z ↔ u=false) := by
  have o := enter (legal q late l) (later q late) g
  obtain ⟨atPay,_,live,_,alarm⟩ := o.choose f hb
  dsimp only
  have atNext := live.read 0 (by decide) (by omega) hb
  rw [run] at atNext
  refine ⟨atPay,atNext,?_,?_⟩
  · intro w h
    have n := mono (show w+1≤2*q+1 by omega)
    rw [run_add]
    exact live.branch w (by omega) (by rw [target_left];omega) hb
  constructor
  · rintro ⟨t,h⟩;exact ((alarm t).mp h).2
  intro e
  have r : 524≤Choice.time (mid q late).left (padding x y) := by
    rw [height,Choice.later];omega
  exact ⟨_,(alarm (Choice.time (mid q late).left (padding x y)-524)).mpr ⟨by omega,e⟩⟩

/-- Number controls from the end, with the last home sweep at zero. -/
def slot (i : Nat) := mid (i/2) (decide (i%2=0))
def out (i : Nat) := target (i/2) (decide (i%2=0))

theorem ordered (i : Nat) : (slot i).left≤(out (i+1)).left := by
  rw [slot,out,height,target_left,target_left]
  by_cases e : i%2=0
  · rw [show (i+1)/2=i/2 by omega,if_pos (by simp [e]),if_neg (by simp;omega)]
    omega
  rw [show (i+1)/2=i/2+1 by omega,if_neg (by simp [e]),if_pos (by simp;omega),
    show 2*(i/2+1)+1=2*(i/2)+1+1+1 by omega,successor (2*(i/2)+1+1),
    successor (2*(i/2)+1)]
  omega

def leave (pad : Nat) (ed : Nat → Bool) (i : Nat) (z : Row) :=
  run (change z (i/2) (decide (i%2=0)) pad (ed i)) 516

def route (pad : Nat) (ed : Nat → Bool) : Nat → Row → Row
  | 0,z => leave pad ed 0 z
  | i+1,z => route pad ed i (run (leave pad ed (i+1) z) (1040*((out (i+1)).left-(slot i).left)))

def result (ed : Nat → Bool) : Nat → Bool → Bool
  | 0,u => u ^^ ed 0
  | i+1,u => result ed i (u ^^ ed (i+1))

variable {x y b i : Nat} {g u : Bool} {z : Row}

theorem scheduled (ed : Nat → Bool) (o : Live x y g (slot i) u z)
    (h : 2*(i/2)+2≤gap x y) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    Live x y g (out 0) (result ed i u) (route (padding x y) ed i z) := by
  induction i generalizing u z with
  | zero => exact (o.choose (ed 0) hb).2.2.1
  | succ i ih =>
    have v := (o.choose (ed (i+1)) hb).2.2.1
    have small : 2*(i/2)+2≤gap x y := by omega
    have a := v.advance (legal (i/2) (decide (i%2=0)) small) (later _ _) (ordered i)
    exact ih a small

/-- Begin at the ordinary unedited launch, run any suffix of the
control opportunities in descending index order and observe the
final detector at its exact original location and time. -/
theorem sequence (ed : Nat → Bool) (x y i : Nat) (g : Bool) (h : 2*(i/2)+2≤gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let z := run (install x y g) (1040*pass x y (slot i))
    let w := route (padding x y) ed i z
    let v := result ed i (decide (y<x))
    current (run w 4) b=some (config .branch v 1 0) ∧
    (∀ t, detector.fires (run w t) ↔ t=Choice.time 2 (padding x y) ∧ v=false) := by
  have o : Live x y g (slot i) (decide (y<x)) (run (install x y g) (1040*pass x y (slot i))) :=
    enter (legal _ _ h) (later _ _) g
  have v := scheduled ed o h hb
  exact ⟨v.read 4 (by decide) (by omega) hb,v.alarm⟩

end Rule30.Two.Loop
