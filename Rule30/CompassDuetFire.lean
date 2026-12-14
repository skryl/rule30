import Rule30.CompassDuetDigit

/-!
Three ways to certify a command. It may coincide with the usual
Radix decision, stop at zero immediately, or promote from zero
to a certified inner command and then return.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet.Panel
open Gray (index)
open Ruler (frame)
variable (q : Panel)

def fires (n v : Nat) := n<v ∧ ∀ t,
  q.event (q.row n) t=decide (t=q.span n v)

theorem standard {n v : Nat} (h : Radix.moves 2 n v) (u : 0≠index n ∨ q.mode=true) :
    q.fires n v := by
  refine ⟨Radix.strict h,?_⟩
  intro t
  rw [event,q.same u]
  exact Radix.Panel.alarm q h _

theorem shortAt {n : Nat} (h : 0=index n) (g : q.raw (q.row n)=false) :
    q.fires n (n+1) := by
  have u : q.span n (n+1)=q.last 0 := by
    rw [←Radix.finish h];exact q.outside h
  refine ⟨Nat.lt_succ_self _,?_⟩
  intro t
  rw [event,q.observed (q.stop h),probe,if_pos rfl,g,if_neg (by decide),u]
  by_cases e : t=q.last 0 <;> simp [e]

theorem spanThree {n v : Nat} (h : 0=index n) (u : 0=index v) (g : Radix.moves 2 (n+1) v) :
    q.span n (v+1)=q.last 0+q.span (n+1) v+q.last 0 := by
  have a := Radix.Panel.future g
  rw [Radix.Panel.span,Radix.Panel.span,Chime.simple u,Sweep.Panel.last,←Nat.mul_add,←Nat.mul_add]
  rw [Chime.simple h] at a ⊢
  apply congrArg (q.P*·)
  omega

theorem longAt {n v : Nat} (h : 0=index n) (u : 0=index v) (g : Radix.moves 2 (n+1) v)
    (b : q.raw (q.row n)=true) : q.fires n (v+1) := by
  refine ⟨by have := Radix.strict g;omega,?_⟩
  intro t
  rw [event,q.triple h b,q.spanThree h u g]
  have e : 0<q.span (n+1) v :=
    Nat.mul_pos (q.e.positive _) (Nat.sub_pos_of_lt (Radix.Panel.future g))
  split
  · rw [show ∀ l : Option (List Nat), (l.map (0 :: ·)).isSome=l.isSome by intro l;cases l <;> rfl]
    have z := Radix.Panel.alarm q g (t-2*q.last 0)
    rw [Radix.Panel.event] at z
    rw [z]
    exact decide_eq_decide.mpr (by omega)
  rw [decide_eq_false (by omega)];rfl

theorem xor {n : Nat} (m : q.mode=false) (h : 0=index n) :
    q.raw (q.row n)=n.testBit 2 := by
  rw [q.fast m,(q.decision h).1,(Sweep.choose h).1]

theorem arrival {n v : Nat} (g : q.fires n v) :
    frame (q.row n) (q.span n v)=q.row v :=
  q.continuous (Nat.le_trans (Nat.le_add_right ..) (Chime.monotone (Nat.le_of_lt g.1)))

end Rule30.Rotor.Front.Pair.Compass.Duet.Panel
