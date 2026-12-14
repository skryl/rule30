import Rule30.Quad.Machine
import Rule30.Front

/-!
The source word grows by 272 positions at every visit. Its transition
is injective on the states admitted by the simulation relation.
-/
namespace Rule30.Quad.Compact
open Station (Ready)

def Last (a n : Nat) := a.testBit n=true ∧ ∀ i : Nat, n<i → a.testBit i=false

variable {a d m : Nat} {x : Row} {b : Bool}

private theorem front (p : Suffix x 1 a) (h : Last a m) :
    Rightmost x (fun _ => false) (1+↑m) := by
  constructor
  · rw [←p m,h.1]
    simp
  intro i hi
  rw [show i=1+↑(i-1).toNat by omega,←p,h.2 _ (by omega)]

private theorem zero (t : Nat) : run (fun _ => false) t = (fun _ => false) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem grows (r : simulation.Rel a x) (h : Last a m) (k : Nat) :
    Last (history a k) (m+k*272) := by
  obtain ⟨p,b,q⟩ := r
  have z := (front p h).after (k*272)
  rw [zero] at z
  have w := epochs q p k
  constructor
  · have y := z.1
    rw [w,show (1:Int)+↑(m+k*272)=1+↑m+↑(k*272) by omega]
    simpa using y
  intro i hi
  rw [w]
  exact z.2 _ (by omega)

private theorem emptyBeyond (p : Suffix x 1 a) (i : Int)
    (hi : i≥2+↑a.log2) : x i=false := by
  rw [show i=1+↑(i-1).toNat by omega,←p]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))

theorem injective {y : Row} (r : simulation.Rel a x) (t : simulation.Rel d y)
    (e : cycle a=cycle d) : a=d := by
  obtain ⟨p,b,h⟩ := r
  obtain ⟨q,c,g⟩ := t
  by_cases same : x=y
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [p,q,same]
  have bound (i : Int) (hi : i>2+↑a.log2+↑d.log2) : x i=y i := by
    rw [emptyBeyond p i (by omega),emptyBeyond q i (by omega)]
  obtain ⟨j,u⟩ := exists_rightmost same bound
  have pos : 0<j := by
    by_cases hi : 0<j
    · exact hi
    apply False.elim
    apply u.1
    rw [show j=0-↑(-j).toNat by omega,h.left,g.left]
  have l := (step h p).2
  have v := (step g q).2
  rw [e] at l
  apply False.elim
  apply (u.after 272).1
  rw [show j+↑(272:Nat) = 1+↑(j+272-1).toNat by omega,←l,←v]

end Rule30.Quad.Compact
