import Rule30.TrackPairReadSingleClear

/-! The same one-cell clock and input on Rule 240 eventually show
only zero. Every finite reader can be checked up to an explicit time.
For the one-bit detector any remaining replies end within two ticks
of the all-zero suffix. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk (epoch reaches)
set_option Elab.async false
set_option maxHeartbeats 1700000

def passive (p : CTS.Program) (w : Word) (t : Nat) :=
  (Queue.code p).row w (address p t-↑t)

variable {p : CTS.Program} {w : Word} {t : Nat}

theorem gone (g : Shift.limit p w≤t) : passive p w t=false := by
  have h := (reaches p (Queue.stamp p w) t).mp g
  rw [passive,Queue.encoded,addressCorrect,path,level,amount,depth,span]
  apply Queue.outside _ _ _ (.inl _)
  unfold Queue.start
  omega

theorem quietShift (g : Shift.limit p w+2≤t) : Reader.hit (passive p w) t=false := by
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨_,⟨_,_,_,v,_⟩,_⟩ := (Reader.atTick ..).mp a
  rw [gone (by omega)] at v
  contradiction

theorem decideShift {m : Nat} (d : Shift.Machine Bool m) (p : CTS.Program) (w : Word) :
    Shift.asks d (passive p w) (Shift.limit p w)=true ↔ ∃t,Shift.hit d (passive p w) t=true :=
  Shift.answer d _ (a:=false) (fun _ => gone)

theorem separates (a : Begins p) (cut : Nat) :
    (∃t,cut<t ∧ Reader.hit (sample p ((Queue.code p).row w)) t=true ∧
      Reader.hit (passive p w) t=false) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,h,l,_⟩
    exact (tail a w cut).mp ⟨t,h,(equivalent ..).mp l⟩
  intro h
  obtain ⟨t,l,k⟩ := (tail a w (cut+Shift.limit p w+2)).mpr h
  exact ⟨t,by omega,(equivalent ..).mpr k,quietShift (by omega)⟩

end Rule30.TrackPairRead.Single
