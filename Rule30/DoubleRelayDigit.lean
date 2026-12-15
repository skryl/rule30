import Rule30.DoubleRelayDigitEdit

/-!
Feed the odd exit into the next credit. The two initial values
start at the same counters. They give opposite physical parity
bits and different X operands at every round. A later parity edit
selects the other continuation and reverses stationary detection.
-/
namespace Rule30.Two.RelayDigit
open Feedback.Five (detector)

def feedback : Table := ⟨fun q r => (q.1,r),fun q => q.2⟩

def answer (w : Nat) : Bool :=
  if _h : w=0 then false else low w ^^ answer (w/2)
termination_by w
decreasing_by omega

theorem feedbackResult (w : Nat) (c : Bool) :
    evaluate feedback w (true,c)=(true,c ^^ answer w) := by
  induction w using Nat.strongRecOn generalizing c with
  | ind w ih =>
    rw [answer]
    split
    · rename_i h;subst w;rw [(empty _ _).1,Bool.xor_false]
    rw [(update _ _ _ (by omega)).1]
    change evaluate feedback (w/2) (true,c ^^ low w)=_
    rw [ih (w/2) (by omega),Bool.xor_assoc]

variable {w d : Nat} {c : Bool} {x y z : Row}

structure Dual (w d : Nat) (c : Bool) (x y : Row) : Prop where
  left : Active feedback (work w) (true,c) d x
  right : Active feedback (work w) (true,!c) d y

def delay (w u : Nat) := 130*(slots (work w)-slots (work u))

theorem initialPair (w : Nat) (c : Bool) :
    Dual w (pad (train feedback (work w))) c
      ((encoding feedback).row (input w (true,c)))
      ((encoding feedback).row (input w (true,!c))) :=
  ⟨active _ _ _,active _ _ _⟩

theorem editedPair (a : Active feedback (work w) (true,c) d x) :
    Dual w d c x (Recurrent.toggle x (center (work w) d+7)) := ⟨a,a.flip⟩

theorem Dual.next (a : Dual w d c x y) (l : 0<w) :
    Dual (w/2) d (c ^^ low w) (run x (period w)) (run y (period w)) := by
  refine ⟨a.left.returned l,?_⟩
  have h := a.right.returned l
  have e : advance feedback (low w) (true,!c)=(true,!(c ^^ low w)) := by
    unfold advance feedback exit;cases c <;> cases low w <;> rfl
  rw [e] at h
  exact h

theorem Dual.amounts (a : Dual w d c x y) (l : 0<w) :
    View feedback (entry w (true,c)) x ∧ View feedback (entry w (true,!c)) y ∧
    View feedback ⟨.first (true,c),w+c.toNat,0⟩ (run x (fillTime w)) ∧
    View feedback ⟨.first (true,!c),w+(!c).toNat,0⟩ (run y (fillTime w)) ∧
    View feedback (tested w (true,c)) (run x (testTime w (true,c))) ∧
    View feedback (tested w (true,!c)) (run y (testTime w (true,!c))) ∧
    run x (testTime w (true,c)) (sensor w (true,c) d)=
      (!run y (testTime w (true,!c)) (sensor w (true,!c) d)) := by
  refine ⟨a.left.view,a.right.view,(a.left.loaded l).view,(a.right.loaded l).view,
    (a.left.tested l).1,(a.right.tested l).1,?_⟩
  rw [(a.left.tested l).2,(a.right.tested l).2,exit,exit]
  cases c <;> cases low w <;> rfl

theorem Dual.sameDate (a : Dual w d c x y) (l : 0<w) :
    let t := decisionTime w
    let i := decisionSite w d
    run x t i=(c ^^ low w) ∧ run y t i=(!(c ^^ low w)) := by
  refine ⟨(a.left.redirect l).1,?_⟩
  rw [(a.right.redirect l).1]
  cases c <;> cases low w <;> rfl

theorem Dual.outcome (a : Dual w d c x y) (t : Nat) :
    (detector.fires (run x t) ↔ t=13*extent (work w) d+4 ∧ c≠answer w) ∧
    (detector.fires (run y t) ↔ t=13*extent (work w) d+4 ∧ c=answer w) := by
  rw [a.left.pulse t,a.right.pulse t,feedbackResult,feedbackResult]
  unfold feedback;cases c <;> cases answer w <;> simp

theorem reverse (a : Active feedback (work w) (true,c) d z) (l : 0<w) (t : Nat) :
    let y := Recurrent.toggle (run z (decisionTime w)) (decisionSite w d)
    detector.fires (run y t) ↔ decisionTime w+t=13*extent (work w) d+4 ∧ c=answer w := by
  have f := redirected a l t
  dsimp only at f ⊢
  rw [f,feedbackResult]
  unfold feedback;cases c <;> cases answer w <;> simp

/-- Reach a later positive quotient by repeated ordinary halving. -/
inductive Later (w : Nat) : Nat → Prop
  | here : Later w w
  | halve {u} (a : Later w u) (l : 0<u) : Later w (u/2)

theorem Dual.later {u : Nat} (a : Dual w d c x y) (l : Later w u) :
    Dual u d (c ^^ answer w ^^ answer u) (run x (delay w u)) (run y (delay w u)) := by
  have f : Dual u d (c ^^ answer w ^^ answer u)
      (run x (delay w u)) (run y (delay w u)) ∧ slots (work u)≤slots (work w) := by
    induction l with
    | here =>
      rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false,delay,Nat.sub_self,Nat.mul_zero,run,run]
      exact ⟨a,Nat.le_refl _⟩
    | @halve v _ p ih =>
      have h := ih.1.next p
      have s := (update feedback v (true,c) p).2
      have k := ih.2
      have eq : delay w v+period v=delay w (v/2) := by unfold delay period;omega
      rw [← run_add,← run_add,eq] at h
      have g : (c ^^ answer w ^^ answer v ^^ low v)=(c ^^ answer w ^^ answer (v/2)) := by
        rw [answer.eq_1 v,dif_neg (by omega)]
        cases low v <;> cases answer (v/2) <;> cases c ^^ answer w <;> rfl
      rw [g] at h
      exact ⟨h,by omega⟩
  exact f.1

end Rule30.Two.RelayDigit
