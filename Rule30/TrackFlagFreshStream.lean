import Rule30.TrackFlagFreshLatch

/-! The abstract payload stream after startup. The time test
is used in the proof to describe which trials reach the receiver.
No time information is supplied to its transition function. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass.Pulse (Word)
open TrackFlag.Slate
open TrackFlag.Glide (P)
open TrackFlag.Walk.Feed (date)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {A : Type} {e r j : Nat} {w : Word}

def heard (p : CTS.Program) (w : Word) (r e : Nat) :=
  matchAt (P p) w e ∧ r+4≤date p e

instance (p : CTS.Program) (w : Word) (r e : Nat) : Decidable (heard p w r e) := by
  unfold heard;infer_instance

def receive (c : Engine p A) (w : Word) (r e : Nat) (s : Gate A) :=
  if heard p w r e then update c s (signal e) else (s,false)

def data (c : Engine p A) (w : Word) (r : Nat) : Nat → Gate A
  | 0 => .wait 0
  | e+1 => (receive c w r e (data c w r e)).1

def report (c : Engine p A) (w : Word) (r e : Nat) :=
  (receive c w r e (data c w r e)).2

theorem later (p : CTS.Program) (f : e≤j) : date p e≤date p j := by
  induction f with
  | refl => exact Nat.le_refl _
  | @step j f h =>
    have a := Solo.room p j
    have b := Solo.room p (j+1)
    have m : date p j≤Solo.finish p j := Nat.le_add_right ..
    change date p e≤date p (j+1)
    omega

theorem silent (c : Engine p A) (w : Word) (d : ¬r+4≤date p e) :
    data c w r e=.wait 0 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have u := later p (Nat.le_succ e)
    have h : ¬heard p w r e := fun k => d (Nat.le_trans k.2 u)
    rw [data,receive,if_neg h]
    exact ih (fun k => d (Nat.le_trans k u))

theorem followsAll (c : Engine p A) (w : Word) (r e : Nat) :
    tracks c (data c w r e) (memory p (P p) w e) := by
  induction e with
  | zero => exact startTracks _ _
  | succ e ih =>
    rw [data,receive]
    by_cases g : heard p w r e
    · rw [if_pos g]
      exact (joined c g.1 ih).1
    rw [if_neg g]
    by_cases a : matchAt (P p) w e
    · rw [silent c w (e:=e) (r:=r) (fun x => g ⟨a,x⟩)]
      exact startTracks _ _
    rw [memory,send,if_neg a]
    exact ih

theorem sound (c : Engine p A) (h : report c w r e=true) : alarm p (P p) w e=true := by
  rw [report,receive] at h
  split at h
  · rename_i g
    exact (joined c g.1 (followsAll c w r e)).2.1 h
  contradiction

theorem awakeLater (c : Engine p A) (d : awake (data c w r e)) (h : e≤j) :
    awake (data c w r j) := by
  induction h with
  | refl => exact d
  | step _ ih =>
    rw [data,receive]
    split
    · obtain ⟨s,k⟩ := ih
      rw [k]
      exact ⟨_,rfl⟩
    exact ih

theorem lockedLater (c : Engine p A) (b : r+4≤date p e)
    (d : locked c (data c w r e) (memory p (P p) w e)) (h : e≤j) :
    locked c (data c w r j) (memory p (P p) w j) := by
  induction h with
  | refl => exact d
  | @step j h ih =>
    rw [data,receive]
    by_cases a : matchAt (P p) w j
    · rw [if_pos (show heard p w r j from ⟨a,Nat.le_trans b (later p h)⟩)]
      exact (remains c a ih).1
    rw [if_neg (show ¬heard p w r j from fun g => a g.1),memory,send,if_neg a]
    exact ih

theorem complete (c : Engine p A) (b : r+4≤date p e)
    (d : locked c (data c w r e) (memory p (P p) w e)) (h : e≤j) :
    report c w r j=alarm p (P p) w j := by
  rw [report,receive]
  by_cases a : matchAt (P p) w j
  · rw [if_pos (show heard p w r j from ⟨a,Nat.le_trans b (later p h)⟩)]
    exact (remains c a (lockedLater c b d h)).2
  rw [if_neg (show ¬heard p w r j from fun g => a g.1),alarm,send,if_neg a]

end Rule30.TrackPairRead.Fresh
