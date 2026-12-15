import Rule30.DoubleTapeThreeSchedule

/-! At most two complete passes after the last possible change of
the zero streams. If no halt occurred, two active labels coincide
at corresponding phases and their future visits agree. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
open Rule30.Two
set_option Elab.async false

variable {d i j t x y : Nat} {p : Table d} {q : State}

abbrev path (p : Table d) (x y : Nat) (q : State) := eval (maps p x y) q
def limit (d x y : Nat) := lead d x y+(d+1)+(d+1)

theorem recur (a : lead d x y≤i) (b : j=i+(d+1) ∨ j=i+(d+1)+(d+1))
    (c : path p x y q i=path p x y q j) (n : Nat) :
    path p x y q (i+n)=path p x y q (j+n) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    have v : maps p x y (j+n)=maps p x y (i+n) := by
      rcases b with e|e
      · rw [show j+n=i+n+(d+1) by omega,stable _ _ _ _ (by omega)]
      rw [show j+n=i+n+(d+1)+(d+1) by omega,stable _ _ _ _ (by omega),
        stable _ _ _ _ (by omega)]
    unfold path at ih ⊢
    rw [←Nat.add_assoc,←Nat.add_assoc,eval,eval,ih,v]

theorem bound (a : ∀ n<t, path p x y q n≠2) (b : path p x y q t=2) :
    t≤limit d x y := by
  by_cases le : t≤limit d x y
  · exact le
  unfold limit at le ⊢
  let r := lead d x y
  have clash (i j : Nat) (lo : r≤i) (u : j=i+(d+1) ∨ j=i+(d+1)+(d+1)) (lt : j<t) :
      path p x y q i≠path p x y q j := by
    intro e
    have h := recur lo u e (t-j)
    rw [Nat.add_sub_of_le (Nat.le_of_lt lt),b] at h
    exact a _ (by omega) h
  change t≤r+(d+1)+(d+1)
  change ¬t≤r+(d+1)+(d+1) at le
  have h := clash r (r+(d+1)) (by omega) (by omega) (by omega)
  have v := clash r (r+(d+1)+(d+1)) (by omega) (by omega) (by omega)
  have w := clash (r+(d+1)) (r+(d+1)+(d+1)) (by omega) (by omega) (by omega)
  have m := a r (by omega)
  have n := a (r+(d+1)) (by omega)
  have o := a (r+(d+1)+(d+1)) (by omega)
  exact False.elim ((show ∀ u v w : State, u≠v → u≠w → v≠w → u≠2 → v≠2 → w≠2 → False
    by decide) _ _ _ h v w m n o)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Schedule
