import Rule30.TrackFrontRestart

namespace Rule30.TrackFront.Restart
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open QueueVeto.FuseTrack.Splice (pack left right)
open Coupler.Wicket (Ready Gate fire Low)
open Decision (Prefix)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 440000

variable {m n w i k : Nat} {f g : Nat → Bool}

theorem halves (h : check (m+1) n w i=true) (l : link i≠0) (b : Bool) :
    cap (link i+b.toNat)≤cap i ∧
    check m (n+1) (pack w n b.toNat) (link i+b.toNat)=true := by
  rw [check,if_neg l] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  cases b
  · exact ⟨h.1.1.1,h.1.2⟩
  exact ⟨h.1.1.2,h.2⟩

theorem bounded (h : check m n w i=true) :
    readRank m i f≤cap i := by
  induction m generalizing n w i f with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [readRank]
    split
    · exact Nat.le_refl _
    next l =>
      have v := halves h l (f 0)
      exact Nat.le_trans (ih v.2) v.1

theorem refineRank (h : check m n w i=true)
    (l : k≤m) (e : ∀j<k,f j=g j) :
    readRank m i f≤readRank k i g := by
  induction k generalizing m n w i f g with
  | zero => exact bounded h
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [readRank,readRank,e 0 (by omega)]
      by_cases u : link i=0
      · rw [if_pos u,if_pos u];exact Nat.le_refl _
      rw [if_neg u,if_neg u]
      apply ih (halves h u (g 0)).2 (by omega)
      exact fun j t => e _ (by omega)

theorem clipped (n w : Nat) (b : Bool) :
    pack w n b.toNat % 2^(n+1)=pack w n b.toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases l : j<n+1
  · rw [decide_eq_true l,Bool.true_and]
  rw [right (by omega),decide_eq_false l,Bool.false_and]
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j-n by omega)
  have v : b.toNat<2 := by cases b <;> decide
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v u)).symm

theorem visit (h : check m n w i=true) (e : Prefix f n w) (d : w%2^n=w) :
    ∃v z,n≤v ∧ v≤n+m ∧ Prefix f v z ∧ z%2^v=z ∧
      leaf v z (readRank m i (fun j => f (n+j)))=true := by
  induction m generalizing n w i with
  | zero =>
    rw [check] at h
    exact ⟨n,w,by omega,by omega,e,d,h⟩
  | succ m ih =>
    rw [readRank]
    by_cases l : link i=0
    · rw [check,if_pos l] at h
      rw [if_pos l]
      exact ⟨n,w,by omega,by omega,e,d,h⟩
    rw [if_neg l,Nat.add_zero]
    obtain ⟨v,z,u,k,b,d,t⟩ := ih (halves h l (f n)).2 e.more (clipped ..)
    rw [show (fun j : Nat => f (n+(j+1)))=(fun j => f (n+1+j)) from
      funext fun j => congrArg f (by omega)]
    exact ⟨v,z,by omega,by omega,b,d,t⟩

end Rule30.TrackFront.Restart
