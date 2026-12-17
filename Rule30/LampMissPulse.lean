import Rule30.LampMissRanks

/-!
The negative comparison recurs in every 56 rounds, regardless of
the contents of the growing word. Between hits the odd ranks at
successive round boundaries decrease strictly.
-/
namespace Rule30.Quick.LampMiss
open LampNand (descent later interior)
open Seven.Library.Steer.Picket.Vault
set_option Elab.async false

def budget (x : Nat) := rank r0 (row x) 1

variable {x : Nat}

theorem budget_spec (h : Ready x) (q : event false x = false) :
    3 ≤ budget x ∧ budget x ≤ 2 * 55 + 1 ∧ budget x % 2 = 1 :=
  initial checkStart h q

theorem spend (h : Ready x) (q : event false x = false) :
    budget (Quick.next x) < budget x := by
  have c (i : Nat) (l : i ≤ 7) : run (row x) i 0 = clock i := by
    rw [h.partial i (by omega),center]
  have a : 3 ≤ rank r0 (row x) 1 ∧ rank r0 (row x) 1 % 2 = 1 :=
    ⟨(budget_spec h q).1,(budget_spec h q).2.2⟩
  have v0 := descent _ (c 0 (by decide)) check0 (fun _ => by exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1<3) a.1))
  have v1 := descent _ (c 1 (by decide)) check1 (fun _ => interior safe1 _)
  have v2 := descent _ (c 2 (by decide)) check2 (fun _ => interior safe2 _)
  have v3 := descent _ (c 3 (by decide)) check3 (fun _ => interior safe3 _)
  have v4 := descent _ (c 4 (by decide)) check4 (fun _ => interior safe4 _)
  have v5 := descent _ (c 5 (by decide)) check5 (fun _ => interior safe5 _)
  have v6 := descent _ (c 6 (by decide)) check6 (fun _ => interior safe6 _)
  have v7 := descent _ (c 7 (by decide)) check7 (by intro e; contradiction)
  change rank r1 (run (row x) 1) 1 < rank r0 (row x) 1 + 1 - rank r0 (row x) 1 % 2 at v0
  change rank r2 (run (row x) 2) 1 < _ at v1
  change rank r3 (run (row x) 3) 1 < _ at v2
  change rank r4 (run (row x) 4) 1 < _ at v3
  change rank r5 (run (row x) 5) 1 < _ at v4
  change rank r6 (run (row x) 6) 1 < _ at v5
  change rank r7 (run (row x) 7) 1 < _ at v6
  change rank r0 (run (row x) 8) 1 < _ at v7
  rw [h.pass] at v7
  unfold budget
  omega

theorem quiet (h : Ready x) {n : Nat} (q : ∀ j ≤ n, event false (word x j) = false) :
    3 + 2*n ≤ budget x := by
  induction n generalizing x with
  | zero => exact (budget_spec h (q 0 (by decide))).1
  | succ n ih =>
    have r (i : Nat) (l : i ≤ n) : event false (word (Quick.next x) i) = false := by
      have e := q (1+i) (by omega)
      rw [word_add] at e
      exact e
    have a := budget_spec h (q 0 (by omega))
    have bnd := budget_spec h.next (r 0 (by omega))
    have c := spend h (q 0 (by omega))
    have d := ih h.next r
    omega

theorem first (h : Ready x) : ∃ i ≤ 55, event false (word x i) = true := by
  apply Classical.byContradiction
  intro no
  have q (i : Nat) (l : i ≤ 55) : event false (word x i) = false := by
    exact Bool.eq_false_iff.mpr (fun a => no ⟨i,l,a⟩)
  have total := quiet h q
  have c := budget_spec h (q 0 (Nat.zero_le _))
  omega

theorem recurring (h : Ready x) (n : Nat) :
    ∃ i, n ≤ i ∧ i ≤ n+55 ∧ event false (word x i) = true := by
  obtain ⟨i,l,d⟩ := first (h.stable n)
  exact ⟨n+i,by omega,by omega,by rw [word_add];exact d⟩

end Rule30.Quick.LampMiss
