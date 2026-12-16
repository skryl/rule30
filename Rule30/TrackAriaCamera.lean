import Rule30.TrackAriaStock

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackDuet (offset mismatch Tail find found base shift site ray read)

/-- Translate by one to reuse Duet's calibration at relative site six. -/
def camera (x : Row) (Y : Dates) (t : Nat) : Row := fun i => movie x Y t (i+1)

def Band (Y : Dates) (T : Nat) := ∀t,T≤t → t≤4*T → receive Y t=false

variable {x : Row} {Y : Dates} {T t : Nat}

theorem ordinary (x : Row) (Y : Dates) (t : Nat) (i : Int) (a : -2<i ∨ receive Y t=false) :
    camera x Y (t+1) i=Rule30.step (camera x Y t) i := by
  by_cases e : receive Y t=true
  · have b := a.resolve_right (by rw [e];decide)
    simp only [camera,movie,e,if_true,Rule30.step,Strike.pin,
      if_neg (show i+1-1≠ -8 by omega),if_neg (show i+1≠ -8 by omega),
      if_neg (show i+1+1≠ -8 by omega)]
    congr 2 <;> omega
  have f : receive Y t=false := by simpa using e
  rw [camera,idle f]
  unfold camera Rule30.step
  congr 2 <;> omega

theorem blank {E : Nat} (l : Tail x E) (Y : Dates) (t : Nat) :
    Tail (camera x Y t) (E+t) := by
  induction t with
  | zero =>
    intro i h
    exact l (i+1) (by omega)
  | succ t ih =>
    intro i g
    rw [ordinary _ _ _ _ (.inl (by omega)),Rule30.step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl

theorem quiet (w : Band Y T) (x : Row) (a : T≤t) (b : t+n≤4*T) :
    movie x Y (t+n)=run (movie x Y t) n :=
  passage x (fun i h g => w i (by omega) (by omega))

end Rule30.TrackAria
