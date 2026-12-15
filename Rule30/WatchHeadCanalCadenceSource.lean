import Rule30.WatchHeadCanalCadence

/-! Every seven-cell block on the original tape produces one
nonempty append. The intervening phase-one data bit can also delay
the first marked visit by a full turn. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
open Compass.Pulse (Word)

def source (k : Nat) (a b c : Bool) := initial (tape k a b c)
def yes (a c : Bool) := a=true ∨ c=true
def marked (k : Nat) (a b c : Bool) := Halts CTS.next goal.marked (source k a b c)
def wait (a b : Bool) := (!a && b).toNat
def turn (k : Nat) (a b : Bool) := size k+7*wait a b
def writes (k : Nat) (a b c : Bool) := a.toNat+b.toNat+c.toNat+k+wait a b
def arrival (k : Nat) (a b c : Bool) :=
  if !a && b then (if c then [true] else [])++lap (k+1) else feed a b c++lap k

variable (k : Nat) (a b c : Bool)

theorem lapSize : (lap k).length=7*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lap,List.length_append,ih,show ring.length=7 from rfl];omega

theorem width : (tape k a b c).length=size k := by simp [tape,size,lapSize];omega

theorem lastRing : lap k++ring=lap (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lap,List.append_assoc,ih]; rfl

theorem active (v : Word) :
    Span (visit (lap k++v)) (7*k) (visit (v++lap k)) k := by
  induction k generalizing v with
  | zero => simp only [lap,List.append_nil,List.nil_append];exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have e := rotates (lap k++v)
    rw [List.append_assoc (lap k)] at e
    have q := join e (ih (v++ring))
    rw [lap,List.append_assoc,show 7*(k+1)=7+7*k by omega,←List.append_assoc v]
    rw [show 1+k=k+1 by omega] at q
    exact q

theorem generation :
    Span (source k a b c) (size k) (visit (feed a b c++lap k)) (a.toNat+b.toNat+c.toNat+k) :=
  join (start a b c (lap k)) (active k (feed a b c))

theorem history :
    Span (source k a b c) (turn k a b) (visit (arrival k a b c)) (writes k a b c) := by
  have g := generation k a b c
  by_cases h : (!a && b)=true
  · simp at h
    obtain ⟨rfl,rfl⟩ := h
    let w := if c then [true] else []
    have r : feed false true c++lap k=ring++(w++lap k) := by
      change (ring++w)++_=_
      rw [List.append_assoc]
    rw [r] at g
    have u := join g (rotates (w++lap k))
    rw [List.append_assoc w,lastRing] at u
    exact u
  simp only [arrival,turn,writes,wait,if_neg h,Bool.eq_false_iff.mpr h,Bool.toNat_false,
    Nat.mul_zero,Nat.add_zero]
  exact g

theorem positive (q : yes a c) :
    ∃ v, arrival k a b c=true::v ∧ 7*k≤v.length ∧ v.length≤7*k+9 := by
  cases a <;> cases b <;> cases c <;>
    simp [arrival,feed,ring,lapSize,yes] at * <;> omega

theorem now (q : yes a c) :
    goal.marked (iterateSource CTS.next (source k a b c) (turn k a b)) := by
  obtain ⟨v,e,_,_⟩ := positive k a b c q
  rw [(history k a b c).1,e]
  exact ⟨rfl,rfl⟩

theorem earlier {i : Nat} (h : i<turn k a b) :
    ¬CTS.halted (iterateSource CTS.next (source k a b c) i) ∧
    ¬goal.marked (iterateSource CTS.next (source k a b c) i) :=
  passing (history k a b c).2.1 h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
