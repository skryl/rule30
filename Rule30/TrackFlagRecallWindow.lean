import Rule30.TrackFlagFreshResult

/-! A retrospective query can use the original one-cell samples
on short windows. Run a cold marker from the four ticks before
T through F+3 and read F+6 if it succeeds. The clock supplies
window boundaries, with no input or CTS transition checks. -/
namespace Rule30.TrackPairRead.Recall
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Slate (matchAt signal)
open TrackFlag.Walk.Feed (date)
open TrackFlag.Glide (P)
open Solo (Stamp view span finish)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {p : CTS.Program} {e i : Nat} {f g : Nat → Bool}

def marker (p : CTS.Program) (f : Nat → Bool) (e : Nat) :=
  Single.Reader.hit (fromTick f (date p e-4)) (span e+7)

def trial (p : CTS.Program) (f : Nat → Bool) (e : Nat) :=
  if marker p f e then some (f (finish p e+6)) else none

theorem detects (a : Stamp p) (w : Word) (e : Nat) :
    marker p (view p ((Queue.code p).row w)) e=true ↔ matchAt (P p) w e := by
  have r := Solo.room p e
  have k : date p e-4+(span e+7)=finish p e+3 := by unfold finish;omega
  rw [marker,Fresh.detected a,k]
  refine ⟨?_,fun h => ⟨e,h,by omega,rfl⟩⟩
  rintro ⟨j,m,_,h⟩
  have y : e=j := by
    have t := congrArg (TrackFlag.Walk.epoch p) (show finish p e+6=finish p j+6 by omega)
    rwa [Solo.appointed,Solo.appointed] at t
  rwa [y]

theorem delivered (a : Stamp p) (w : Word) (e : Nat) :
    trial p (view p ((Queue.code p).row w)) e=
      if matchAt (P p) w e then some (signal e) else none := by
  simp only [trial,detects a]
  split
  · rename_i h;rw [Solo.payload a.1 h.1 h.2]
  rfl

def window (p : CTS.Program) (e : Nat) : List Nat :=
  (List.range (span e+8)).map (date p e-4+·) ++ [finish p e+6]

theorem size (p : CTS.Program) (e : Nat) : (window p e).length=span e+9 := by
  simp [window]

theorem samples (h : i∈window p e) :
    date p e-4≤i ∧ i≤finish p e+6 := by
  simp only [window,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at h
  have d := Solo.room p e
  unfold finish at *
  rcases h with ⟨k,u,j⟩|j <;> omega

theorem sameMarker (h : ∀t,t<i → f t=g t) :
    Single.Reader.state f i=Single.Reader.state g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Single.Reader.state,Single.Reader.state,ih (fun j l => h j (by omega)),h i (by omega)]

theorem localTrial (h : ∀i,i∈window p e → f i=g i) :
    trial p f e=trial p g e := by
  have y (j : Nat) (l : j≤span e+7) :
      fromTick f (date p e-4) j=fromTick g (date p e-4) j :=
    h _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)))
  have z := h (finish p e+6) (List.mem_append.mpr (.inr (by simp)))
  rw [trial,trial,marker,marker,Single.Reader.hit,Single.Reader.hit,
    sameMarker (i:=span e+7) (fun j l => y j (by omega)),y _ (Nat.le_refl _),z]

end Rule30.TrackPairRead.Recall
