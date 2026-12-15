import Rule30.DoubleRelayMassEdit

/-!
Changing one cell switches the rate on the whole remaining quotient.
Both tested operands agree, then the gap grows by eight per group.
The effect survives at every later positive return. A separate family
exhibits arbitrarily many strict increases at that common instruction.
-/
namespace Rule30.Two.RelayMass
open RelayDigit (work low extent period answer)
open RelayRadix (Digit spin Active Dual alter gap)
open Feedback.Five (detector)

variable {w d j n u : Nat} {a : Digit} {x y z : Row} {c high : Bool}

theorem oneSite (w : Nat) (i : Int) :
    row w (true,true) i≠row w (true,false) i ↔ i=6*↑(RelayDigit.size tape w)+7 :=
  RelayDigit.oneSite _ _ _

structure Split (w d : Nat) (c : Bool) (x y : Row) : Prop where
  before : Branch w d (true,c) x
  after : Branch w d (true,!c) y

theorem switch (v : Active spin w (true,c) d z) (l : 0<w) :
    let x := run z (testTime w)
    Split w d c x (Recurrent.toggle x (site w d)) :=
  ⟨branch v l,(branch v l).flip⟩

theorem Split.test (s : Split w d c x y) :
    let pc := fun r => test (low w,true) r
    x (site w d)=c ∧ y (site w d)=(!c) ∧
    View ⟨pc c,6*w+1,0⟩ x ∧ View ⟨pc (!c),6*w+1,0⟩ y :=
  ⟨s.before.test.2,s.after.test.2,s.before.test.1,s.after.test.1⟩

theorem Split.groups (s : Split w d c x y) (k : j≤w/2) :
    let x' := run x (conversion j)
    let y' := run y (conversion j)
    let left := account w j (true,c)
    let right := account w j (true,!c)
    View left x' ∧ View right y' ∧
    left.x=12*(w/2-j) ∧ left.x=right.x ∧ gap left.y right.y=8*j+2 ∧
    x' (port w d j+6)=false ∧ y' (port w d j+6)=false ∧
    x' (port w d j+7)=c ∧ y' (port w d j+7)=(!c) := by
  obtain ⟨a,b,f⟩ := s.before.rates k
  obtain ⟨g,h,r⟩ := s.after.rates k
  refine ⟨a,g,rfl,rfl,?_,by simpa using b,by simpa using h,f,r⟩
  cases c <;> simp [account,stepDigitOn,RelayRadix.apply,spin,weight,
    stride,RelayRadix.half,RelayRadix.value,gap,Bool.toNat] <;> omega

theorem Split.next (s : Split w d c x y) :
    Dual (w/2) d (stepDigitOn (low w) (true,c)) true
      (run x (waitTime w)) (run y (waitTime w)) :=
  ⟨s.before.next,s.after.next⟩

theorem Split.pulse (s : Split w d c x y) (t : Nat) :
    (detector.fires (run x t) ↔ testTime w+t=13*extent (work w) d+4 ∧ spin.accept (true,c)≠answer w) ∧
    (detector.fires (run y t) ↔ testTime w+t=13*extent (work w) d+4 ∧ spin.accept (true,c)=answer w) := by
  rw [s.before.pulse,s.after.pulse]
  cases c <;> cases answer w <;> simp [spin]

theorem amounts (v : Dual w d a high x y) (l : 0<w) :
    let b := alter high a
    View (entry w a) x ∧ View (entry w b) y ∧
    gap (entry w a).y (entry w b).y=(if high then 8*w+2 else 1) ∧
    View (tested w a) (run x (testTime w)) ∧ View (tested w b) (run y (testTime w)) ∧
    gap (tested w a).x (tested w b).x=(if high then 4*w+1 else 0) := by
  refine ⟨entryView v.left l,entryView v.right l,?_,(branch v.left l).test.1,
    (branch v.right l).test.1,?_⟩
  all_goals
    rcases a with ⟨g,r⟩
    cases high <;> cases g <;> cases r <;>
      simp [entry,tested,gap,alter,donor,weight,RelayRadix.value,credit,stride,Bool.toNat] <;> omega

theorem Split.later (s : Split w d c x y) (r : RelayRadix.Drop (w/2) n u) (l : 0<u) :
    let t := waitTime w+RelayDigit.delay (w/2) u
    ∃ a b, View (entry u a) (run x t) ∧ View (entry u b) (run y t) ∧
      gap (entry u a).y (entry u b).y=(if low n then 1 else 8*u+2) := by
  obtain ⟨a,g⟩ := s.next.later r
  obtain ⟨p,q,e,_⟩ := amounts g l
  rw [← run_add] at p q
  refine ⟨_,_,p,q,?_⟩
  rw [e]
  cases low n <;> rfl

/-- Each repetition visits the same source PC with a strict increase
    followed by a decrease. All three records have X empty. -/
inductive Rises : Nat → Row → Prop
  | done (x : Row) : Rises 0 x
  | next {x : Row} {u n : Nat} (l : 0<u)
      (a : View ⟨start,0,16*u+1⟩ x)
      (b : View ⟨start,0,24*u+2⟩ (run x (period (4*u))))
      (c : View ⟨start,0,4*u+1⟩ (run x (period (4*u)+period (2*u))))
      (tail : Rises n (run x (period (4*u)+period (2*u)))) :
      Rises (n+1) x

theorem rises (n u : Nat) (l : 0<u)
    (v : Active spin (4^n*u) (false,true) d z) : Rises n z := by
  induction n generalizing z with
  | zero => exact .done _
  | succ n ih =>
    let k := 4^n*u
    have h : 0<k := Nat.mul_pos (Nat.pow_pos (by decide)) l
    rw [show 4^(n+1)*u=4*k by rw [Nat.pow_succ,Nat.mul_comm (4^n),Nat.mul_assoc]] at v
    have a := v.next (by omega)
    rw [show low (4*k)=false by simp [low,show 4*k%2=0 by omega],
      show 4*k/2=2*k by omega] at a
    change Active spin (2*k) (true,false) _ _ at a
    have b := a.next (by omega)
    rw [show low (2*k)=false by simp [low,show 2*k%2=0 by omega],
      show 2*k/2=k by omega,← run_add] at b
    change Active spin k (false,true) _ _ at b
    refine .next h ?_ ?_ (entryView b h) (ih b)
    · have e := entryView v (by omega)
      simpa [entry,weight,RelayRadix.value,stride,Bool.toNat,← Nat.mul_assoc] using e
    have e := entryView a (by omega)
    simpa [entry,weight,RelayRadix.value,stride,Bool.toNat,← Nat.mul_assoc] using e

theorem repeated (n u : Nat) (l : 0<u) : Rises n (row (4^n*u) (false,true)) :=
  rises n u l (installed _ _)

end Rule30.Two.RelayMass
