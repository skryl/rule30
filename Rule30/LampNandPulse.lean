import Rule30.LampNandRanks
import Rule30.LampNandHigh

/-!
Every 151 rounds contain a transfer of zero, every 145 a transfer of
one. The bounds hold from every round, independently of word length.
-/
namespace Rule30.Quick.LampNand
open Seven.Library.Steer.Picket.Vault
set_option Elab.async false

structure Certificate (b : Bool) where
  r0 : Tree
  r1 : Tree
  r2 : Tree
  r3 : Tree
  r4 : Tree
  r5 : Tree
  r6 : Tree
  r7 : Tree
  check0 : holds r0 r1 true = true
  check1 : holds r1 r2 true = true
  check2 : holds r2 r3 true = true
  check3 : holds r3 r4 true = true
  check4 : holds r4 r5 true = true
  check5 : holds r5 r6 true = true
  check6 : holds r6 r7 true = true
  check7 : holds r7 r0 false = true
  checkStart : start b r0 = true
  safe1 : later r1 = true
  safe2 : later r2 = true
  safe3 : later r3 = true
  safe4 : later r4 = true
  safe5 : later r5 = true
  safe6 : later r6 = true

def certificate : (b : Bool) → Certificate b
  | false => ⟨Low.r0, Low.r1, Low.r2, Low.r3, Low.r4,
      Low.r5, Low.r6, Low.r7, Low.check0, Low.check1,
      Low.check2, Low.check3, Low.check4, Low.check5, Low.check6,
      Low.check7, Low.checkStart, Low.safe1, Low.safe2, Low.safe3,
      Low.safe4, Low.safe5, Low.safe6⟩
  | true => ⟨High.r0, High.r1, High.r2, High.r3, High.r4,
      High.r5, High.r6, High.r7, High.check0, High.check1,
      High.check2, High.check3, High.check4, High.check5, High.check6,
      High.check7, High.checkStart, High.safe1, High.safe2, High.safe3,
      High.safe4, High.safe5, High.safe6⟩

variable {b : Bool} (v : Certificate b)

def budget (x : Nat) := rank v.r0 (row x) 1

variable {x : Nat}

theorem budget_spec (h : Ready x) (q : transferOf b x = false) :
    3 ≤ budget v x ∧ budget v x ≤ 2 * bound b + 1 ∧ budget v x % 2 = 1 :=
  initial v.checkStart h q

theorem spend (h : Ready x) (q : transferOf b x = false) :
    budget v (Quick.next x) < budget v x := by
  have c (i : Nat) (l : i ≤ 7) : run (row x) i 0 = clock i := by
    rw [h.partial i (by omega),center]
  have a : 3 ≤ rank v.r0 (row x) 1 ∧ rank v.r0 (row x) 1 % 2 = 1 :=
    ⟨(budget_spec v h q).1,(budget_spec v h q).2.2⟩
  have v0 := descent _ (c 0 (by decide)) v.check0 (fun _ => by exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1<3) a.1))
  have v1 := descent _ (c 1 (by decide)) v.check1 (fun _ => interior v.safe1 _)
  have v2 := descent _ (c 2 (by decide)) v.check2 (fun _ => interior v.safe2 _)
  have v3 := descent _ (c 3 (by decide)) v.check3 (fun _ => interior v.safe3 _)
  have v4 := descent _ (c 4 (by decide)) v.check4 (fun _ => interior v.safe4 _)
  have v5 := descent _ (c 5 (by decide)) v.check5 (fun _ => interior v.safe5 _)
  have v6 := descent _ (c 6 (by decide)) v.check6 (fun _ => interior v.safe6 _)
  have v7 := descent _ (c 7 (by decide)) v.check7 (by intro e; contradiction)
  change rank v.r1 (run (row x) 1) 1 < rank v.r0 (row x) 1 + 1 - rank v.r0 (row x) 1 % 2 at v0
  change rank v.r2 (run (row x) 2) 1 < _ at v1
  change rank v.r3 (run (row x) 3) 1 < _ at v2
  change rank v.r4 (run (row x) 4) 1 < _ at v3
  change rank v.r5 (run (row x) 5) 1 < _ at v4
  change rank v.r6 (run (row x) 6) 1 < _ at v5
  change rank v.r7 (run (row x) 7) 1 < _ at v6
  change rank v.r0 (run (row x) 8) 1 < _ at v7
  rw [h.pass] at v7
  unfold budget
  omega

theorem quiet (h : Ready x) {n : Nat} (q : ∀ j ≤ n, transferOf b (word x j) = false) :
    3 + 2*n ≤ budget v x := by
  induction n generalizing x with
  | zero => exact (budget_spec v h (q 0 (by decide))).1
  | succ n ih =>
    have r (i : Nat) (l : i ≤ n) : transferOf b (word (Quick.next x) i) = false := by
      have e := q (1+i) (by omega)
      rw [word_add] at e
      exact e
    have a := budget_spec v h (q 0 (by omega))
    have bnd := budget_spec v h.next (r 0 (by omega))
    have c := spend v h (q 0 (by omega))
    have d := ih h.next r
    omega

theorem first (b : Bool) (h : Ready x) : ∃ i ≤ bound b, transferOf b (word x i) = true := by
  apply Classical.byContradiction
  intro no
  let v := certificate b
  have q (i : Nat) (l : i ≤ bound b) : transferOf b (word x i) = false := by
    exact Bool.eq_false_iff.mpr (fun a => no ⟨i,l,a⟩)
  have total := quiet v h q
  have c := budget_spec v h (q 0 (Nat.zero_le _))
  omega

theorem recurring (b : Bool) (h : Ready x) (n : Nat) :
    ∃ i, n ≤ i ∧ i ≤ n+bound b ∧ transferOf b (word x i) = true := by
  obtain ⟨i,l,d⟩ := first b (h.stable n)
  exact ⟨n+i,by omega,by omega,by rw [word_add];exact d⟩

end Rule30.Quick.LampNand
