import Rule30.DoubleLiveRouteScaleMachine

/-!
The turn is selected by a genuine zero test. Even, nonempty passes
change orientation and can select a different rate. Odd passes either
raise the fixed alarm or remain silent forever.
-/
namespace Rule30.Two.Scale
open Halve (side used swap_side)

variable {p m n k u x y : Nat} {Q : Type} {z : Row} {s : Config (PC p Q)}
variable {fast r : Bool} {q : Q} (tab : Table Q)

private theorem rejected (h : ¬Halve.alarm.eventually z) (t : Nat)
    (v : Config (PC p Q)) (e : v.pc=.reject) :
    ∃ d : Nat, 0<d ∧ Rel p Q v (run (run z t) d) ∧
      ∀ j<d, ¬Halve.alarm.fires (run (run z t) j) := by
  cases v with
  | mk pc x y =>
    change pc=.reject at e
    subst pc
    refine ⟨1,by decide,.reject ?_,?_⟩
    · rintro ⟨i,g⟩
      rw [← run_add,← run_add] at g
      exact h ⟨_,g⟩
    intro j _ g
    rw [← run_add] at g
    exact h ⟨_,g⟩

theorem zero (a : At p m n k u 0 (used y r) z) :
    Next tab (test p k fast q 0 y r) (run z (scan p m k u (used y r))) := by
  rw [Next,test,empty]
  cases r with
  | true =>
    have b : At p m n k u 0 (2*y+1) z := a
    by_cases e : k%2=0
    · have h : side k=false := decide_eq_false (by omega)
      refine ⟨59,by decide,?_,(b.accept e).2⟩
      rw [← run_add,h]
      exact .stop (b.accept e).1
    have h : side k=true := decide_eq_true (by omega)
    rw [h]
    exact rejected (b.reject e) _ _ rfl
  | false =>
    cases y with
    | zero => exact rejected a.empty _ _ rfl
    | succ y =>
      have b : At p m n k u 0 (2*(y+1)) z := a
      simp only [Nat.succ_ne_zero,decide_false,miss,Bool.false_eq_true,if_false,changeSide]
      rw [← swap_side]
      let t := scan p m k u (2*(y+1))
      let w := scan p m (k+1) (lift u fast) 0
      have l : t<w := (b.turn fast).1
      refine ⟨w-t,by omega,?_,?_⟩
      · change Rel p Q (orient (side (k+1)) (.test (side (k+1)) (tab.choose q) true false q)
          (rate p fast*(y+1)) 0) (run (run z t) (w-t))
        rw [← run_add,show t+(w-t)=w by omega]
        have h : Rel p Q (test p (k+1) (tab.choose q) q (rate p fast*(y+1)) 0 false)
            (run z w) := .test (b.next fast)
        simpa only [test,Nat.mul_zero] using h
      intro j v
      change ¬Halve.alarm.fires (run (run z t) j)
      rw [← run_add]
      exact (b.turn fast).2 (t+j) (Nat.le_add_right _ _) (by change t+j<w;omega)

theorem instruction (h : Rel p Q s z) (l : ¬stopped (program p tab) s) : Next tab s z := by
  cases h with
  | @test m n k u x y fast r z q a =>
    cases x with
    | zero => exact zero tab a
    | succ x => exact debit tab a
  | inc a => exact earn tab a _
  | reject a => exact rejected a 0 _ rfl
  | stop => exact False.elim (l rfl)

theorem finished (h : Rel p Q s z) (l : stopped (program p tab) s) :
    Halve.alarm.fires z := by
  cases h with
  | stop a => exact a
  | test =>
    simp only [stopped,test,orient,program] at l
    split at l <;> contradiction
  | inc =>
    simp only [stopped,credit,orient,program] at l
    split at l <;> contradiction
  | reject => contradiction

def simulation (p : Nat) (tab : Table Q) : Realizes (program p tab) Halve.alarm where
  Rel := Rel p Q
  advance := instruction tab
  finish h l := ⟨0,finished tab h l⟩

end Rule30.Two.Scale
