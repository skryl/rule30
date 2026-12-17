import Rule30.TrackFlagSoloRecover

/-! The western edge has two more reliable sites behind 110.
At odd ages the sixth and seventh sites have opposite values.
They carry the packet bit three ticks after the closing marker. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open TrackFlag.Walk.Feed (date valid wins)
open Single (Begins front edgeBits)
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {e t : Nat} {w : Word}

theorem four (a : Begins p) (l : 2≤t) : front p t 4=true := by
  induction l with
  | refl =>
    rw [show (2:Nat)=1+1 by rfl,Single.step,show (4:Int)-2=2 by decide,show (4:Int)-1=3 by decide,
      (edgeBits a 1 (by decide)).2.1,(edgeBits a 1 (by decide)).2.2]
    rfl
  | @step t h ih =>
    have z : 2≤t := h
    rw [Single.step,show (4:Int)-2=2 by decide,(edgeBits a t (by omega)).2.1,ih]
    simp [localRule]

theorem five (a : Begins p) (l : 3≤t) : front p t 5=decide (t%2=1) := by
  cases t with
  | zero => omega
  | succ t =>
    rw [Single.step,show (5:Int)-2=3 by decide,show (5:Int)-1=4 by decide,
      (edgeBits a _ (by omega)).2.2,four a (by omega)]
    by_cases h : t%2=1
    · simp [localRule,h,show (t+1)%2≠1 by omega]
    simp [localRule,h,show (t+1)%2=1 by omega]

theorem six (a : Begins p) (l : 4≤t) : front p t 6=decide (t%2=1) := by
  induction l with
  | refl =>
    rw [show (4:Nat)=3+1 by rfl,Single.step,show (6:Int)-2=4 by decide,show (6:Int)-1=5 by decide,
      four a (by decide),five a (by decide)]
    rfl
  | @step t h ih =>
    have z : 4≤t := h
    rw [Single.step,show (6:Int)-2=4 by decide,show (6:Int)-1=5 by decide,
      four a (by omega),five a (by omega),ih]
    by_cases u : t%2=1
    · simp [localRule,u,show (t+1)%2≠1 by omega]
    simp [localRule,u,show (t+1)%2=1 by omega]

theorem seven (a : Begins p) (l : 6≤t) : front p t 7=false := by
  induction l with
  | refl =>
    rw [show (6:Nat)=5+1 by rfl,Single.step,show (7:Int)-2=5 by decide,show (7:Int)-1=6 by decide,
      five a (by decide),six a (by decide)]
    rfl
  | @step t h ih =>
    have z : 6≤t := h
    rw [Single.step,show (7:Int)-2=5 by decide,show (7:Int)-1=6 by decide,
      five a (by omega),six a (by omega),ih]
    simp [localRule]

theorem payload (a : Begins p) (g : valid p e) (h : wins w e) :
    view p ((Queue.code p).row w) (finish p e+6)=TrackFlag.Slate.signal e := by
  let j : Int := if TrackFlag.Slate.signal e then 6 else 5
  have f := fromWest g h (span e+6) (ray e-j) (by unfold j;split <;> omega)
  rw [show date p e+(span e+6)=finish p e+6 by unfold finish;omega,
      show 1+(span e+6)=span e+7 by omega] at f
  have d : ray e-j= -2*↑(span e+7:Nat)+(12-j) := by unfold ray depth;omega
  rw [atRay (sixth g)]
  change frame _ _ (ray e-j)=_
  rw [f,d,←Single.front]
  unfold j
  cases z : TrackFlag.Slate.signal e
  · exact seven a (by omega)
  exact (six a (by omega)).trans (decide_eq_true (by unfold span;omega))

end Rule30.TrackPairRead.Solo
