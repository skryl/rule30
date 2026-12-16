import Rule30.DoubleRelayBobbinTrackForgetCrop

/-! The stationary observer can permanently forget an initial part of any length. Retaining half the history plus a logarithmic margin eventually gives the correct decision at every ordinary tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Forget
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Origin (core Stream)
open Locator (log Paired extent choices westSpan present Samples tape)
set_option Elab.async false

/-- At every tick discard about the first half of the record. The
retained margin is logarithmic, independent of both the unknown start
and the input. -/
def discard (B : Nat) := (B-B.log2)/2

def recent (p : CTS.Program) (r : Samples) :=
  alarm p (r.drop (discard (r.length-1)))

theorem retained (B : Nat) :
    2*(B+1-discard B)≤B+B.log2+3 := by
  unfold discard
  omega

variable {p : CTS.Program} {w : Word} {s B : Nat}

theorem current (q : p.size=8) (l : 2^(westSpan p w s+1)≤B) :
    recent p (tape p w s B)=true ↔ present p w (s+B) := by
  have z : 0<B := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l
  have y := (Nat.le_log2 (show B≠0 by omega)).mpr l
  have d := Nat.log2_le_self B
  rw [recent,Locator.length,Nat.add_sub_cancel]
  apply now q
  · unfold discard
    omega
  have h : 2*Clock.bound (Queue.stamp p w)≤2^(westSpan p w s+1) := by
    unfold Clock.bound
    rw [←Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold Locator.westSpan Locator.extent;omega)
  omega

/-- Even a fresh recording over an interval of the form [d,3d]
suffices once d outgrows a fixed seed cost and a linear ordinary
start cost. -/
theorem third (q : p.size=8) {d : Nat} (l : westSpan p w s≤d)
    (h : Clock.bound (Queue.stamp p w)≤d) :
    alarm p (tape p w (s+d) (2*d))=true ↔ present p w (s+3*d) := by
  have e : westSpan p w (s+d)=westSpan p w s+d := by
    unfold Locator.westSpan Locator.extent
    omega
  rw [alarm,complete (by rw [e];omega) (by rw [e];omega),Locator.length]
  dsimp only
  rw [show s+d+(2*d+1-1)=s+3*d by omega]
  exact Locator.checked q

def repeating (p : CTS.Program) (x : Row) :=
  ∀k,∃B,k≤B ∧ recent p (Origin.clip x (B+1))=true

theorem repeats (q : p.size=8) (s : Nat) :
    repeating p (run ((Queue.code p).row w) s) ↔
    ∀k,∃t,k≤t ∧ present p w t := by
  let z := 2^(westSpan p w s+1)
  have hz : 0≤z := Nat.zero_le _
  constructor
  · intro h k
    obtain ⟨B,l,f⟩ := h (z+k)
    exact ⟨_,show k≤s+B by omega,(current (s:=s) (w:=w) (B:=B) q (show z≤B by omega)).mp f⟩
  intro h k
  obtain ⟨t,l,a⟩ := h (s+z+k)
  refine ⟨t-s,by omega,(current (s:=s) (w:=w) (B:=t-s) q (show z≤t-s by omega)).mpr ?_⟩
  rwa [Nat.add_sub_of_le (show s≤t by omega)]

namespace Fixed
open Latch.Script (program board)
variable {n : Nat} (q : Bobbin.Script.Table n) (c : Bobbin.Script.State n)

theorem machine (s : Nat) :
    repeating program (run (board q c) s) ↔ Halts (Two.step q) (Two.stopped q) c :=
  (repeats (w:=Latch.Script.tape q c) Latch.Script.eight s).trans
    ((Locator.repeats (w:=Latch.Script.tape q c) Latch.Script.eight s).symm.trans
      (Locator.Fixed.machine q c s))

end Fixed

end Rule30.DoubleRelay.Bobbin.Track.Forget
