import Rule30.CyclicScanHornRepairTrain

/-! Every actual bit read and every appendant, including the transient and the space occupied by a damaged flag. At all unaffected steps the configuration evolves by literal CTS.next. -/
namespace Rule30.CyclicScan.HornRepair
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

open Edit Test

theorem follows (p : Nat) (s : Test) (j : Nat) : Fits p s j := by
  by_cases z : j=0
  · subst j
    exact fits (opening p s) (startAt p s)
  by_cases u : j<date p
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
    unfold date at u
    have h := waitingAt p s n (by omega)
    rw [show 2*p-n+(if sourceBit s then 0 else 1)=
      2*p-n.succ+(if sourceBit s then 0 else 1)+1 by omega,moreZeros,List.append_assoc] at h
    exact fits (waiting p s _ (by omega) u) h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  by_cases b : sourceBit s=true
  · match n with
    | 0 =>
      have h := arrival p s
      rw [b] at h
      exact fits (launched p s b) (u:=zero) h
    | 1 => exact fits (passed p s b) (afterLaunch p s b)
    | m+2 =>
      rw [show date p+(m+2)=tailAt p m by unfold tailAt;omega]
      obtain ⟨a,c,v,h,f,_⟩ := repeatBlock p s m b
      exact fits h ((growth p s b m).trans f)
  have e : s=clean false := by rcases s with (_|_)|e <;> first | rfl | contradiction
  subst s
  have h := quiet p n
  by_cases r : n%2=0
  · rw [if_pos r] at h
    exact fits (quietOdd p _ (by omega) (by unfold date;omega)) h
  rw [if_neg r] at h
  exact fits (quietEven p (date p+n) (by omega) (by unfold date;omega)) (u:=zero) h

theorem present (p : Nat) (s : Test) (k : Nat) :
    ∃v,queue p s k=head p s k::v := by
  let j := k/4
  obtain ⟨v,h⟩ := follows p s j
  change queue p s (4*j)=head p s (4*j)::head p s (4*j+1)::head p s (4*j+2)::
    head p s (4*j+3)::v at h
  rcases (show k=4*j ∨ k=4*j+1 ∨ k=4*j+1+1 ∨ k=4*j+1+1+1 by unfold j;omega)
    with g|g|g|g
  · rw [g,h];exact ⟨_,rfl⟩
  · rw [g,queue,h];exact ⟨_,rfl⟩
  · rw [g,queue,queue,h];exact ⟨_,rfl⟩
  rw [g,queue,queue,queue,h];exact ⟨_,rfl⟩

theorem pop (p : Nat) (s : Test) (k : Nat) :
    ∃v,queue p s k=head p s k::v ∧ queue p s (k+1)=v++push p s k := by
  obtain ⟨v,e⟩ := present p s k
  exact ⟨v,e,by rw [queue,e];rfl⟩

def configuration (p : Nat) (s : Test) (k : Nat) :=
  Seal.state compiled k (queue p s k)

theorem exactStep (p : Nat) (s : Test) (k : Nat) (h : ∀e,s=patch e → k≠atPop p e) :
    configuration p s (k+1)=CTS.next (configuration p s k) := by
  obtain ⟨v,f,g⟩ := pop p s k
  have a : push p s k=Bell.emit compiled k (head p s k) := by
    rw [push_eq]
    cases s with
    | clean b => rfl
    | patch e => rw [revise,if_neg (h e rfl)]
  rw [configuration,configuration,f,g,a,Seal.consume]

theorem ordinaryOrbit (p : Nat) (b : Bool) (k : Nat) :
    after (start original (input p b)) k=configuration p (clean b) k := by
  induction k with
  | zero => rw [source,after,iterateSource];rfl
  | succ k ih =>
    rw [add _ k,ih,exactStep p _ k (by intro e h;contradiction)]
    rfl

end Rule30.CyclicScan.HornRepair
