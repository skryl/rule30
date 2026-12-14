import Rule30.DualPatch

/-!
As a separate test of causation, set only the two command cells on
the physical sampled row. Both new command cells after one update
depend on the substituted register by the selected truth table.
-/
namespace Rule30.Twin.Dual
open RingScan

def test (p : Program) (s : Pair) (h k : Nat) (t : Pair) (n : Nat) :=
  atTime (set (view p s h k) (address k) t) (tick h (k+n)-tick h k)

variable (p : Program) (s : Pair) (h k : Nat) (t : Pair)

theorem interval (n i : Nat) (a : i<width h (6*k)) :
    test p s h k t n i=atTime (seedAt p s k t) (tick h (k+n)) i := by
  have same (r : Nat) :
      atTime (set (view p s h k) (address k) t) r i=
      atTime (atTime (seedAt p s k t) (tick h k)) r i := by
    rw [run_eq _ r,run_eq _ r]
    apply local_steps
    exact fun _ _ _ => (localized _ _ _ _ _ _ (by omega)).symm
  have b : tick h k≤tick h (k+n) := increasing _ _ _ (by omega)
  rw [test,same,following,Nat.add_sub_of_le b]

theorem horizon (n : Nat) (a : n≤h+1) :
    ports (test p s h k t n) (address (k+n))=eval (shift p k) t n :=
  (read_ports (enough _ _ _ a) (interval p s h k t n)).trans (future _ _ _ _ _ _).1

theorem response :
    ports (test p s h k t 1) (address (k+1))=p k t := by
  rw [horizon _ _ _ _ _ _ (by omega),eval,eval,shift,Nat.add_zero]

theorem first_only (b : Bool) :
    set (view p s h k) (address k) ⟨b,(eval p s k).b⟩=
      replace (view p s h k) (address k+12) b := by
  funext j
  rw [set,replace,← value p s h k]
  split <;> first | rfl | skip
  split
  · subst j;rfl
  rfl

theorem second_only (b : Bool) :
    set (view p s h k) (address k) ⟨(eval p s k).a,b⟩=
      replace (view p s h k) (address k+32) b := by
  funext j
  rw [set,replace,← value p s h k]
  split
  · subst j;rw [if_neg (by omega)];rfl
  rfl

end Rule30.Twin.Dual
