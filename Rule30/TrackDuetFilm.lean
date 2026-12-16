import Rule30.TrackChorusResult
import Rule30.ForwardLoomB75MeterTrack

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000

abbrev Film := Nat → Row
abbrev Dates := Nat → Nat

def Fire (D : Dates) (t : Nat) := ∃k,D k=t

open scoped Classical
noncomputable def before (x : Row) (D : Dates) : Film
  | 0 => x
  | t+1 => Rule30.step (if Fire D t then setPin (before x D t) true
                        else before x D t)


variable {D : Dates} {x : Row} {t s : Nat}

theorem idle (l : ¬Fire D t) :
    before x D (t+1)=Rule30.step (before x D t) := by
  rw [before,if_neg l]

theorem edit (l : Fire D t) :
    before x D (t+1)=Rule30.step (setPin (before x D t) true) := by
  rw [before,if_pos l]

theorem ordinary (D : Dates) (x : Row) (t : Nat) (i : Int) (w : -2<i) :
    before x D (t+1) i=Rule30.step (before x D t) i := by
  by_cases v : Fire D t
  · rw [edit v]
    simp only [Rule30.step,setPin,if_neg (show i-1≠ -3 by omega),
      if_neg (show i≠ -3 by omega),if_neg (show i+1≠ -3 by omega)]
  rw [idle v]

theorem stretch (x : Row) (l : ∀t,s≤t → t<s+n → ¬Fire D t) :
    before x D (s+n)=run (before x D s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,idle (l _ (by omega) (by omega)),ih (fun t a b => l t a (by omega))]
    rfl

theorem leave (x : Row) (y : Fire D s) (v : 0<n)
    (l : ∀t,s<t → t<s+n → ¬Fire D t) :
    before x D (s+n)=run (setPin (before x D s) true) n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt v)
  rw [show s+m.succ=s+1+m by omega,stretch x (fun t a b => l t (by omega) (by omega)),
    edit y,show Nat.succ m=1+m by omega,run_add];rfl

end Rule30.TrackDuet
