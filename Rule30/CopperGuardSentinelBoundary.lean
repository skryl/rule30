import Rule30.CopperGuardSentinelReadback

/-!
The echo depth bound is attained by a finite comparison on
the initial row. This is a readback of the literal input, not
evidence of running a halt program or detecting a later halt.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state successor)
open GuardFork (zeros)

def literal (w : Word) (i : Nat) := strip echo w 0 ((base echo).tap (32+48*i))

theorem inject (x y : Word) (e : x.length=y.length)
    (a : ∀ i<x.length,literal x i=literal y i) : x=y := by
  apply Decidable.byContradiction
  intro h
  obtain ⟨w,u,v,g,p⟩ := distinct x y e h
  have b := (sharp w u v g).1
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact b (a w.length (by simp [stage]))
  exact b (a w.length (by simp [stage])).symm

theorem keeps (x : Word) (h : true∈x) (i : Nat) : true∈(state echo x i).tape := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [successor]
    cases a : state echo x i with
    | mk j w =>
      rw [a] at ih
      cases w with
      | nil => contradiction
      | cons b w =>
        cases b <;> simp [CTS.next,echo] at ih ⊢
        exact ih

theorem drains (n : Nat) : CTS.halted (state echo (zeros n) n) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show zeros (n+1)=trial n false by
      rw [trial,zeros,zeros,List.replicate_succ']]
    rw [successor,last];rfl

theorem clean (x : Word) (h : true∉x) : x=zeros x.length := by
  induction x with
  | nil => rfl
  | cons b w ih =>
    have a := ih (fun e => h (List.mem_cons_of_mem _ e))
    cases b
    · rw [List.length_cons,zeros,List.replicate_succ]
      exact congrArg (false::·) a
    exact False.elim (h (List.mem_cons_self ..))

theorem exactInput (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial echo w) ↔ w=zeros w.length := by
  constructor
  · rintro ⟨i,h⟩
    apply clean
    intro e
    have a := keeps w e i
    rw [show (state echo w i).tape=[] from h] at a
    contradiction
  intro e
  rw [e]
  exact ⟨_,drains _⟩

theorem probe (w : Word) :
    (∀ i<w.length,literal w i=literal (zeros w.length) i) ↔
      Halts CTS.next CTS.halted (CTS.initial echo w) := by
  rw [exactInput]
  constructor
  · exact inject _ _ (by simp [zeros])
  intro h i _
  exact congrArg (fun x => literal x i) h

def available (n : Nat) (film : Nat → Nat → Bool) :=
  ∀ i<n, film 0 (((base echo).tap (32+48*i)-(base echo).tap (32+48*(n-1))).toNat)=
    literal (zeros n) i

theorem attained (w : Word) :
    available w.length (scan (32+48*(w.length-1)) w) ↔
      Halts CTS.next CTS.halted (CTS.initial echo w) := by
  rw [←probe,available]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  have h : (base echo).tap (32+48*(w.length-1))≤(base echo).tap (32+48*i) := by
    rcases Nat.eq_or_lt_of_le (show i≤w.length-1 by omega) with a|a
    · rw [a];exact Int.le_refl _
    exact Int.le_of_lt ((base echo).decreasing (by omega))
  have a : 32+48*(w.length-1)≤(socket echo w).command+1 := by
    change _≤GuardFork.index (program echo) (guard w)+1
    unfold GuardFork.index GuardFork.early GuardFork.cycle GuardFork.cost
    rw [length,show GuardFork.span (program echo)=24 from rfl]
    omega
  rw [scan,sameTap _ _ _ a,show (base echo).tap (32+48*(w.length-1))+
    ↑(((base echo).tap (32+48*i)-(base echo).tap (32+48*(w.length-1))).toNat)=
    (base echo).tap (32+48*i) by omega]
  rfl

end Rule30.Copper.GuardSentinel
