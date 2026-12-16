import Rule30.TrackFrontDecision

namespace Rule30.TrackFront.Decision
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseTrack.Splice (pack cover drive)
open Center.Reverse (word short)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 480000

open QueueVeto.FuseTrack.Splice (left right)

variable {p : Int} {r m n w i k : Nat} {f g : Nat → Bool}

theorem halves (h : check p r (m+1) n w i=true) (l : link i≠0) (b : Bool) :
    cap (link i+b.toNat)≤cap i ∧
    check p r m (n+1) (pack w n b.toNat) (link i+b.toNat)=true := by
  rw [check,if_neg l] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  cases b
  · exact ⟨h.1.1.1,h.1.2⟩
  exact ⟨h.1.1.2,h.2⟩

theorem bounded (h : check p r m n w i=true) :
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

theorem refineRank (h : check p r m n w i=true)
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

def Prefix (f : Nat → Bool) (n w : Nat) :=
  ∀j<n,f j=w.testBit j

theorem Prefix.more (h : Prefix f n w) :
    Prefix f (n+1) (pack w n (f n).toNat) := by
  intro j l
  by_cases u : j<n
  · rw [left u,h _ u]
  rw [right (by omega),show j=n by omega,Nat.sub_self]
  cases f n <;> decide

theorem visit (h : check p r m n w i=true) (e : Prefix f n w) :
    ∃v z,n≤v ∧ v≤n+m ∧ Prefix f v z ∧
      leaf p v z r (readRank m i (fun j => f (n+j))) := by
  induction m generalizing n w i with
  | zero =>
    rw [check,decide_eq_true_eq] at h
    exact ⟨n,w,by omega,by omega,e,h⟩
  | succ m ih =>
    rw [readRank]
    by_cases l : link i=0
    · rw [check,if_pos l,decide_eq_true_eq] at h
      rw [if_pos l]
      exact ⟨n,w,by omega,by omega,e,h⟩
    rw [if_neg l,Nat.add_zero]
    obtain ⟨v,z,u,k,b,t⟩ := ih (halves h l (f n)).2 e.more
    rw [show (fun j : Nat => f (n+(j+1)))=(fun j => f (n+1+j)) from
      funext fun j => congrArg f (by omega)]
    exact ⟨v,z,by omega,by omega,b,t⟩

end Rule30.TrackFront.Decision
