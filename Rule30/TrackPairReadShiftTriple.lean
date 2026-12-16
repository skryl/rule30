import Rule30.TrackPairReadShiftResult

/-! Exact three-bit shape of a report. It is the actual wavefront
from the fixed source at ray −2 after the certified blank interval. -/
namespace Rule30.TrackPairRead.Shift
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk
open TrackFlag.Walk.Reader
open TrackFlag.Glide (Starts)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem second {x : Row} {t n : Nat} {r : Int}
    (h : clear x t r n) (b : 0<n) (v : frame x t (r+2*↑n)=true) :
    frame x (t+n) (r+1)=true := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases a : n=0
    · subst n
      rw [TrackFlag.Walk.update,h _ (by omega) (by omega),
        show r+1+1=r+2*↑(0+1:Nat) by omega,v]
      rfl
    rw [show t+(n+1)=t+1+n by omega]
    apply ih (advance h) (by omega)
    rw [TrackFlag.Walk.update,h _ (by omega) (by omega),h _ (by omega) (by omega),
      show r+2*↑n+2=r+2*↑(n+1:Nat) by omega,v]
    rfl

theorem shape {p : CTS.Program} {w : Word} {t : Nat} (g : Starts p)
    (h : Reader.hit (input p ((Queue.code p).row w)) t=true) :
    input p ((Queue.code p).row w) t=⟨false,true,true⟩ := by
  obtain ⟨l,m⟩ := bits g h
  obtain ⟨e,f,b,rfl⟩ := (Reader.atTick g w t).mp h
  have a : clear ((Queue.code p).row w) (date p e) (TrackFlag.Walk.ray e) (duration e) :=
    (triangle ..).mp ((TrackFlag.Walk.result f).mpr b)
  have j := second a (by unfold duration;omega) (marker p w e)
  have v : view p ((Queue.code p).row w) (finish p e) 2=true := by
    rw [view,(endAt p e).1,show TrackFlag.Walk.ray e-1+↑(finish p e)+2=
      TrackFlag.Walk.ray e+1+↑(finish p e) by omega]
    exact j
  simp only [Reader.sample] at l m ⊢
  rw [l,m,v]

end Rule30.TrackPairRead.Shift
