import Rule30.CopperGuardBatchMove

/-!
The same input-independent opportunity samples all positive slots
low and all quiet slots high. At actual command K each pair also
presents exactly its own literal head bit on this same ray.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardFork (Socket)
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Ruler (frame)

theorem factor (k p : Nat) (h : p%4=1) (b : Bool) (w : Word) :
    ∃ z, p*age k (b::w)=2^k+2^(k+1)*z ∧ z%2=(!b).toNat := by
  refine ⟨p/2+p*(3+b.toNat+2*body w),?_,?_⟩
  · have a : p*2^k=2^k+2^(k+1)*(p/2) := by
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.add_comm,←Nat.mul_succ,show (2*(p/2)).succ=p by omega,Nat.mul_comm]
    rw [GuardMarch.phase,Nat.mul_add,a,Nat.add_assoc,Nat.mul_left_comm p,
      Nat.mul_add (2^(k+1))]
  have u : p%2=1 := by omega
  rw [Nat.add_mod,Nat.mul_mod,u]
  cases b <;> simp [Bool.toNat] <;> omega

theorem literal (c : Clock) (k p d : Nat) (h : p%4=1) (a : read c k d=true)
    (b : Bool) (w : Word) : c.row (d+p*age k (b::w)) (c.tap (k+1))=b := by
  obtain ⟨z,f,g⟩ := factor k p h b w
  rw [f,←Nat.add_assoc,c.stride,←read,a,g]
  cases b <;> decide

variable (s n j : Nat) (h : j≤s)

include h

theorem onTime (b : Bool) :
    (current s n j b (rank s n)).tape.head?=some b := by
  cases b
  · rw [ready _ _ _ h]
    change (Siren.render (Siren.train (volume s n))).head?=_
    rw [show volume s n=volume s n-1+1 by unfold volume;omega,Siren.more]
    rfl
  rw [quietLoad _ _ _ h];rfl

theorem direct (b : Bool) :
    (board s n j b).row (stamp s n j b (rank s n)) (socket s n).ray=b := by
  have x := view s n (input s n j b) (rank s n+1) (stamp s n j b (rank s n)) (Nat.le_refl _)
  rw [tap _ _ _ _ (Nat.le_refl _),entry,Nat.add_assoc,←Nat.mul_add,
    absolute _ _ _ h] at x
  obtain ⟨w,e⟩ : ∃ w,(current s n j b (rank s n)).tape=b::w := by
    have a := onTime s n j h b
    cases t : (current s n j b (rank s n)).tape with
    | nil => rw [t] at a;contradiction
    | cons u w =>
      rw [t,List.head?_cons] at a
      exact ⟨w,by rw [Option.some.inj a]⟩
  rw [e] at x
  have z := base (clock s n) s n
  rw [phase,gap,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at z
  exact x.trans (literal _ _ _ _ (residue s n) z b w)

theorem observed :
    (board s n j false).row (target s n) (socket s n).ray=false := by
  have a := view s n (input s n j false) (rank s n+1) (target s n) (Nat.le_refl _)
  have e : age 0 (input s n j false)+target s n=gap s n j+loadAge s n := by
    change origin s n j+_=_
    have := ageK s n j h
    have := launch s n j h
    omega
  rw [tap _ _ _ _ (Nat.le_refl _),entry,Nat.add_assoc,←Nat.mul_add,e,Nat.mul_add,
    ←Nat.add_assoc] at a
  have l : loadAge s n = age (rank s n)
      (false::true::true::false::Siren.render (Siren.train (volume s n-1))) := by
    unfold loadAge
    rw [show volume s n=volume s n-1+1 by unfold volume;omega,Siren.more]
    rfl
  rw [l] at a
  exact a.trans (literal _ _ _ _ (residue s n) (calibrated s n j h) false _)

theorem skew :
    entry s n (input s n j true) =
      entry s n (input s n j false)+2^(rank s n+1)*mult s n := by
  rw [entry,entry,gapPair _ _ _ h,origin,Nat.mul_add,Nat.mul_comm (mult s n) (2^_),
    Nat.add_assoc]

theorem value (b : Bool) :
    (board s n j b).row (target s n) (socket s n).ray=b := by
  cases b
  · exact observed s n j h
  have f (b : Bool) := view s n (input s n j b) (rank s n+1) (target s n) (Nat.le_refl _)
  have g := f true
  have e := f false
  rw [tap _ _ _ _ (Nat.le_refl _),skew _ _ _ h,Nat.add_right_comm,(clock s n).stride,
    decide_eq_true (odd _ _)] at g
  rw [tap _ _ _ _ (Nat.le_refl _)] at e
  rw [←e,show (sender s n (input s n j false)).row (target s n)
    ((clock s n).tap (rank s n+1))=false from observed s n j h] at g
  exact g

theorem latch (b : Bool) :
    run (seed s n (input s n j b)) (socket s n).tick ((socket s n).port+31)=b := by
  rw [←(socket s n).position,date]
  exact value s n j h b

end Rule30.Copper.GuardBatch
