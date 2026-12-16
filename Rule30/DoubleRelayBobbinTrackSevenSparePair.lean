import Rule30.DoubleRelayBobbinTrackSevenSpareAlarm
import Rule30.DoubleRelayBobbinTrackSevenWheelPair

/-! Two nonoverlapping occurrences of an ordered phase pair.
A high is a repeated left endpoint, a possible right endpoint,
or a reset. Silent slots do not change the logical state. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Wheel (previous found again)
open Beat (low hit latest)

def update (l r : Bool) (s : State) : State :=
  if s=4 then 4 else
  if l then (if s.val<2 then 1 else 3) else
  if r ∧ s=1 then 2 else if r ∧ s=3 then 4 else
  if s.val<2 then 0 else 2

def pair (a b : Nat) : Program where
  next q s bit := if bit then update (decide (q.val=a)) (decide (q.val=b)) s else s
  quiet q := if q.val=a then 1 else 0
  spare q bit := by
    by_cases h : q.val=a <;> cases bit <;> simp [h,update] <;>
      split <;> decide
  closed q bit := by cases bit <;> rfl

def second (a b : Nat) (u : Nat → Bool) (n : Nat) :=
  ∃i,i<n ∧ u i=true ∧ date i%7=b ∧ previous a u i ∧ found a b u i

def Valid (a b : Nat) (u : Nat → Bool) (n : Nat) (s : State) :=
  (2≤s.val ↔ found a b u n) ∧ (s=4 ↔ second a b u n) ∧
  (s≠4 → (s.val%2=1 ↔ previous a u n))

variable {u : Nat → Bool} {n a b : Nat} {s : State}

theorem more (a b : Nat) (u : Nat → Bool) (n : Nat) :
    second a b u (n+1) ↔ second a b u n ∨
      (u n=true ∧ date n%7=b ∧ previous a u n ∧ found a b u n) := by
  constructor
  · rintro ⟨i,l,y⟩
    by_cases e : i=n
    · exact .inr (e ▸ y)
    exact .inl ⟨i,by omega,y⟩
  rintro (⟨i,l,y⟩|v)
  · exact ⟨i,by omega,y⟩
  exact ⟨n,by omega,v⟩

theorem low_step (v : Valid a b u n s) (e : u n=false) : Valid a b u (n+1) s := by
  unfold Valid
  rw [again,more,previous,low e]
  simpa only [e,Bool.false_eq_true,false_and,or_false] using v

theorem check (l r : Bool) (s : State) (d : l=true → r≠true) :
    let t := update l r s
    (2≤t.val ↔ 2≤s.val ∨ r=true ∧ s.val%2=1) ∧
    (t=4 ↔ s=4 ∨ r=true ∧ s.val%2=1 ∧ 2≤s.val) ∧
    (t≠4 → (t.val%2=1 ↔ l=true)) := by decide +revert +kernel

theorem high_step (v : Valid a b u n s) (e : u n=true) (d : a≠b) :
    Valid a b u (n+1) ((pair a b).next (phase n) s true) := by
  unfold Valid
  rw [again,more,e,eq_self,true_and,true_and,←v.1,←v.2.1]
  by_cases h : s=4
  · rw [h]
    simp [pair,update]
    intros;decide
  rw [←v.2.2 h,previous,hit e]
  have k := check (decide (date n%7=a)) (decide (date n%7=b)) s
    (by intro y z;exact d ((of_decide_eq_true y).symm.trans (of_decide_eq_true z)))
  simpa only [pair,phase,decide_eq_true_eq,↓reduceIte] using k

theorem correct (d : a≠b) (u : Nat → Bool) (n : Nat) :
    Valid a b u n (scan (pair a b) u n) := by
  induction n with
  | zero => simp [scan,Valid,found,previous,latest,second]
  | succ n ih =>
    rw [scan]
    cases e : u n with
    | true => exact high_step ih e d
    | false => exact low_step ih e

end Rule30.TrackChime.Seven.Spare
