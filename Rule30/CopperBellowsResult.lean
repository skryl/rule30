import Rule30.CopperBellowsMonitor

/-! Every actual terminal cycle of the compiled two-counter program contains forty disjoint stationary reports. Every high in such a cycle contains its own reports. These are lower bounds on repeated detection, not a count of cycles. -/
namespace Rule30.Copper.Bellows
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

/-- A sequence of disjoint complete local reports inside [a,b). -/
def copies (z : Row) (a b r : Nat) :=
  ∃f : Fin r → Nat,(∀i,a≤f i ∧ f i+13<b ∧ listen z (f i)) ∧
    ∀i j,i.val<j.val → f i+13<f j

variable {x y j : Nat}

private theorem times {r i j : Nat} (h : i≤j) :
    2^i*r≤2^j*r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem many (h : x≤y) {a b r : Nat} (p : date x y≤a) (l : 2^r*a≤b) :
    copies (Forte.row x y) a b r := by
  have v (i : Fin r) : ∃t,2^i.val*a≤t ∧ t+13<2^(i.val+1)*a ∧ listen (Forte.row x y) t := by
    have d : date x y≤2^i.val*a := Nat.le_trans p (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact window h d
  let f (i : Fin r) := Classical.choose (v i)
  have g (i : Fin r) : 2^i.val*a≤f i ∧ f i+13<2^(i.val+1)*a ∧ listen (Forte.row x y) (f i) :=
    Classical.choose_spec (v i)
  refine ⟨f,?_,?_⟩
  · intro i
    exact ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (g i).1,
      Nat.lt_of_lt_of_le (g i).2.1 (Nat.le_trans (times i.isLt) l),(g i).2.2⟩
  intro i j r
  exact Nat.lt_of_lt_of_le (g i).2.1 (Nat.le_trans (times r) (g j).1)

theorem perCycle (e : terminal x y j) :
    copies (Forte.row x y) (time x y j) (time x y (j+40)) 40 :=
  many (positive e) (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (delivered e))) (period e)

theorem perHigh (e : terminal x y j) (i : Nat) (l : i<40)
    (h : High (Scale.initial x y) (j+i)) :
    copies (Forte.row x y) (time x y (j+i)) (time x y (j+i+1)) (growth i) := by
  have a : date x y≤time x y j := by have := delivered e;omega
  exact many (positive e) (Nat.le_trans a (ordered (Nat.le_add_right _ _))) (long e i l h)

theorem recurring (x y : Nat) :
    Track.Mirror.halts x y ↔ ∃j,∀k,
      let n := j+40*k
      terminal x y n ∧ Triple (Scale.initial x y) n ∧
      copies (Forte.row x y) (time x y n) (time x y (n+40)) 40 ∧
      ∀i,i<40 → High (Scale.initial x y) (n+i) →
        copies (Forte.row x y) (time x y (n+i)) (time x y (n+i+1)) (growth i) := by
  constructor
  · intro h
    obtain ⟨j,a⟩ := (Track.Latch.Script.correct Track.Mirror.program
      (Track.Mirror.start x y)).stable h
    exact ⟨j,fun k => ⟨(a k).1,(a k).2,perCycle (a k).1,perHigh (a k).1⟩⟩
  rintro ⟨_,a⟩
  exact (Track.Mirror.decides x y).mpr (positive (a 0).1)

end Rule30.Copper.Bellows
