import Rule30.LampLoopRanks

/-!
Short instructions carrying each command value recur from every
round. So do pairs of successive short instructions.
-/
namespace Rule30.Quick.LampLoop.Pulse
open LampNand (descent later interior)
open Seven.Library.Steer.Picket.Vault
set_option Elab.async false

structure Certificate (b : Request) where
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

def certificate : (b : Request) → Certificate b
  | .off => ⟨Off.r0, Off.r1, Off.r2, Off.r3, Off.r4,
      Off.r5, Off.r6, Off.r7, Off.check0, Off.check1,
      Off.check2, Off.check3, Off.check4, Off.check5, Off.check6,
      Off.check7, Off.checkStart, Off.safe1, Off.safe2, Off.safe3,
      Off.safe4, Off.safe5, Off.safe6⟩
  | .on => ⟨On.r0, On.r1, On.r2, On.r3, On.r4,
      On.r5, On.r6, On.r7, On.check0, On.check1,
      On.check2, On.check3, On.check4, On.check5, On.check6,
      On.check7, On.checkStart, On.safe1, On.safe2, On.safe3,
      On.safe4, On.safe5, On.safe6⟩
  | .again => ⟨Again.r0, Again.r1, Again.r2, Again.r3, Again.r4,
      Again.r5, Again.r6, Again.r7, Again.check0, Again.check1,
      Again.check2, Again.check3, Again.check4, Again.check5, Again.check6,
      Again.check7, Again.checkStart, Again.safe1, Again.safe2, Again.safe3,
      Again.safe4, Again.safe5, Again.safe6⟩

variable {b : Request} (v : Certificate b)

def budget (x : Nat) := rank v.r0 (row x) 1

variable {x : Nat}

theorem budget_spec (h : Ready x) (q : event b x = false) :
    3 ≤ budget v x ∧ budget v x ≤ 2 * bound b + 1 ∧ budget v x % 2 = 1 :=
  initial v.checkStart h q

theorem spend (h : Ready x) (q : event b x = false) :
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

theorem quiet (h : Ready x) {n : Nat} (q : ∀ j ≤ n, event b (word x j) = false) :
    3 + 2*n ≤ budget v x := by
  induction n generalizing x with
  | zero => exact (budget_spec v h (q 0 (by decide))).1
  | succ n ih =>
    have r (i : Nat) (l : i ≤ n) : event b (word (Quick.next x) i) = false := by
      have e := q (1+i) (by omega)
      rw [word_add] at e
      exact e
    have a := budget_spec v h (q 0 (by omega))
    have bnd := budget_spec v h.next (r 0 (by omega))
    have c := spend v h (q 0 (by omega))
    have d := ih h.next r
    omega

theorem first (b : Request) (h : Ready x) : ∃ i ≤ bound b, event b (word x i) = true := by
  apply Classical.byContradiction
  intro no
  let v := certificate b
  have q (i : Nat) (l : i ≤ bound b) : event b (word x i) = false := by
    exact Bool.eq_false_iff.mpr (fun a => no ⟨i,l,a⟩)
  have total := quiet v h q
  have c := budget_spec v h (q 0 (Nat.zero_le _))
  omega

theorem recurring (b : Request) (h : Ready x) (n : Nat) :
    ∃ i, n ≤ i ∧ i ≤ n+bound b ∧ event b (word x i) = true := by
  obtain ⟨i,l,d⟩ := first b (h.stable n)
  exact ⟨n+i,by omega,by omega,by rw [word_add];exact d⟩

end Rule30.Quick.LampLoop.Pulse
