import Rule30.CopperCaveat

/-! A real difference can reach any chosen deeper raw Queue tap.
The upper tape need no longer be sacrificed when a sender is
mounted below that tap. The delay is still chosen in advance. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (Panel launch limit)

theorem fall (f : Nat → Bool) (n : Nat) (a : f 0=true) (b : f n=false) :
    ∃ i<n, f i=true ∧ f (i+1)=false := by
  induction n with
  | zero => rw [a] at b; contradiction
  | succ n ih =>
    cases v : f n with
    | true => exact ⟨n,by omega,v,b⟩
    | false =>
      obtain ⟨i,l,e⟩ := ih v
      exact ⟨i,by omega,e⟩

variable (q : Panel)

theorem anti (s k : Nat) :
    q.stream (s+2^k) (q.tap k)=(!q.stream s (q.tap k)) := by
  simpa using q.stride s k 1

theorem crossing (s k h : Nat) (a : h≤k) :
    ∃ w<2^(k+1), q.stream (s+w) (q.tap k)=true ∧
      q.stream (s+2^h+w) (q.tap k)=false := by
  have start : ∃ t≤2^k, q.stream (s+t) (q.tap k)=true := by
    cases e : q.stream s (q.tap k) with
    | true => exact ⟨0,Nat.zero_le _,e⟩
    | false => exact ⟨_,Nat.le_refl _,by rw [anti,e];rfl⟩
  obtain ⟨t,b,v⟩ := start
  let f (i : Nat) := q.stream (s+t+i*2^h) (q.tap k)
  have l : 2^(k-h)*2^h=2^k := by rw [←Nat.pow_add,Nat.sub_add_cancel a]
  have e : f (2^(k-h))=false := by unfold f;rw [l,anti,v];rfl
  obtain ⟨i,n,g,d⟩ := fall f _ (by simpa [f] using v) e
  have r := Nat.mul_lt_mul_of_pos_right n (Nat.two_pow_pos h)
  unfold f at d g
  rw [Nat.succ_mul] at d
  refine ⟨t+i*2^h,by rw [Nat.pow_succ];omega,?_,?_⟩
  · rwa [←Nat.add_assoc]
  rwa [show s+2^h+(t+i*2^h)=s+t+(i*2^h+2^h) by omega]

theorem headAge (j : Nat) (u : Word) :
    launch j (true::u)=launch j (false::u)+2^(j+1) := by
  have a := Queue.pop j true u
  rw [←Queue.pop j false u,Queue.skip,Queue.skip] at a
  simp only [if_true, Bool.false_eq_true, if_false] at a
  omega

theorem choose (j k U : Nat) (u : Word) (p : j<k) :
    ∃ w<2^(k+1), ∀ b : Bool,
      q.after (q.deck j (b::u)) (U+w) (q.tap k)=(!b) := by
  obtain ⟨w,e,g,f⟩ := crossing q (launch j (false::u)+U) k (j+1) p
  refine ⟨w,e,fun b => ?_⟩
  rw [Queue.Panel.deck,q.clock]
  cases b with
  | false => rw [←Nat.add_assoc];exact g
  | true =>
    rw [headAge,show ∀ m, m+2^(j+1)+(U+w)=m+U+2^(j+1)+w from fun _ => by omega]
    exact f

end Rule30.Copper
