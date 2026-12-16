import Rule30.DoubleRelayBobbinTrackFlareEchoDiodeFirst
import Rule30.DoubleRelayBobbinTrackFlareEchoIntercept
import Rule30.DoubleRelayBobbinTrackFlareEchoBobbin

/-! Test the OR stream on productive and draining inputs and after
one physical intervention on any generated Intercept command. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho.Diode
open Rotor.Front.Pair.Compass.Queue.Flare
open Intercept (seed slot tickAt turn path)
open ForwardLoom.Bobbin.Fifo (scan)
set_option Elab.async false

def test (film : Nat → Row) (t : Nat) :=
  5≤t ∧ ¬∃p,∀i≤5,sensor (film (t-5+i))=note (p+i)

theorem test_run (x : Row) (t : Nat) : test (run x) t ↔ report x t := by
  unfold test report good fits
  simp only [←run_add]

theorem test_clear {film : Nat → Row} (h : ∀i,sensor (film i)=note (8+i)) (t : Nat) :
    ¬test film t := by
  rintro ⟨_,b⟩
  exact b ⟨8+(t-5),fun i _ => by rw [h,Nat.add_assoc]⟩

private theorem enabled (m : Nat) (v : Bool) : Armed (seed m v) (site 0) := by
  apply armed
  intro i l
  rw [seed,Intercept.board,if_neg (by unfold Mill.point Mill.base;omega)]

theorem live (m : Nat) :
    early (seed m true) (tickAt (slot m)+52) ∧
    (∀k,∃u,tickAt (slot m)+26*k+54≤u ∧ u≤tickAt (slot m)+39*k+82 ∧ report (seed m true) u) ∧
    (∀t,¬report (seed m false) t) := by
  have h := enabled m true
  refine ⟨?_,?_,?_⟩
  · exact timing h (fired m)
  · intro k
    obtain ⟨u,l,r,b⟩ := echo h (fired m) k
    exact ⟨u,by omega,by omega,b⟩
  intro t
  apply silent (enabled m false)
  intro a
  obtain ⟨u,b⟩ := (FlareEcho.result (enabled m false)).2.1.mpr a
  exact b ((intercept m false).no rfl u)

theorem generated {m : Nat} (l : 0<m) (v : Bool) :
    repeats (Intercept.code.row (Intercept.input m v)) ↔
      Halts CTS.next CTS.halted (Intercept.beginAt (Intercept.input m v)) := by
  rw [←language l,Intercept.encoded v l]
  exact (result (enabled m v)).2.trans (FlareEcho.result (enabled m v)).2.2.symm

/-- The edit cannot cause a false six-tick window crossing the edit date. -/
theorem suppressed (m j : Nat) (l : turn m≤j) (u : j≤slot m) (t : Nat) :
    ¬test (veto m j) t := by
  apply test_clear
  intro i
  dsimp only [veto]
  split
  · exact before (enabled m true) (fired m) (by unfold tickAt at *;omega)
  rw [Intercept.back m j l u]
  have g (r : Int) (a : r≤1) : run (Intercept.interceptEdit (seed m true) (slot m) j)
      (i-tickAt j) r=bit (38+39*↑i+r) := by
    rw [seed,Intercept.restore (Intercept.armed (slot m)) (by unfold turn at l;omega) u _
      (by unfold Mill.delta;omega),Nat.add_sub_of_le (by omega)]
    congr 1;omega
  change sensor (run (Intercept.interceptEdit (seed m true) (slot m) j) (i-tickAt j))=_
  rw [sensor,g _ (by decide),g _ (by decide),clock]
  congr 1 <;> exact same (by omega)

theorem reel (w : Reel.Word) :
    repeats (Reel.Full.code.row w) ↔ Halts CTS.next CTS.halted (Reel.Full.origin w) :=
  (result (prepared w)).2.trans ((FlareEcho.result (prepared w)).2.1.symm.trans (exhaustion w))

theorem bobbin (n : Nat) (w : List Bool) (b : w.count true≤2) :
    repeats ((Bobbin.Two.code n).row w) ↔ Bobbin.Two.halts w := by
  have l : (scan 0 w).ones.length≤2 := by rw [Bobbin.Two.countHigh];exact b
  rw [←two n w b,Bobbin.Two.place n w l]
  have h := (Bobbin.Two.socket n (scan 0 w).write (Bobbin.Two.idOf (scan 0 w).ones)).rest.ready.armed
  exact (result h).2.trans (FlareEcho.result h).2.2.symm

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho.Diode
