import Rule30.DoubleRelayBobbinTrackFlareEchoWave
import Rule30.CompassQueueFlareReelFullResult
import Rule30.CompassQueueFlareColumnTime

/-! Re-use Reel.Full without changing a single site. Every finite word
has the same seven-site monitor. On an exhausting tape the first
report comes two ticks after the original spatial alarm, and reports
continue arbitrarily late. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
set_option Elab.async false

theorem armed {x : Row} (h : ∀i<13,x i=Mill.Socket.bare i) : Armed x (site 0) := by
  constructor
  · intro i l
    rw [h _ (by unfold site at l;omega),Mill.Socket.bare]
    congr 1;unfold site;omega
  have e : word x (site 0) 4=word Mill.Socket.bare (site 0) 4 :=
    Center.words_equal fun i l => h _ (by unfold site;omega)
  rw [e];decide +kernel

private theorem pair {x : Row} {t : Nat} (h : Mill.First (Mill.double (Mill.trace x 2)) t) :
    Column.initialPair x (t-1) := by
  have u := h.1.1
  refine ⟨⟨h.1.2.1,?_⟩,?_⟩
  · rw [Nat.sub_add_cancel u]
    exact h.1.2.2
  intro i l g
  exact h.2 (i+1) (by omega) ⟨by omega,by rw [Nat.add_sub_cancel];exact g.1,g.2⟩

theorem prepared (v : Reel.Word) : Armed (Reel.Full.code.row v) (site 0) := by
  rw [Reel.Full.encoded]
  exact armed fun i l => Reel.Full.outside v i (.inl (by omega))

/-- There is no selected time, command rank, or external schedule in
the alarm. The input and both periodic backgrounds are Reel's own. -/
theorem exhaustion (v : Reel.Word) :
    (∃t,alarm (run (Reel.Full.code.row v) t)) ↔
      Halts CTS.next CTS.halted (Reel.Full.origin v) := by
  rw [(result (prepared v)).2.1,←Column.equivalence (prepared v),←Reel.Full.intrinsic]
  constructor
  · rintro ⟨t,g⟩
    exact ⟨t+1,by omega,by rw [Nat.add_sub_cancel];exact g.1,g.2⟩
  rintro ⟨t,l,a,b⟩
  exact ⟨t-1,a,by rw [Nat.sub_add_cancel l];exact b⟩

theorem replay (v : Reel.Word) :
    recurring (Reel.Full.code.row v) ↔ Halts CTS.next CTS.halted (Reel.Full.origin v) :=
  (result (prepared v)).2.2.trans ((result (prepared v)).2.1.symm.trans (exhaustion v))

theorem reports {v : Reel.Word} (h : Halts CTS.next CTS.halted (Reel.Full.origin v)) :
    let x := Reel.Full.code.row v
    let f := Reel.due v.length+1
    alarm (run x f) ∧ (∀u<f,clear (run x u)) ∧
    ∀k,∃u,f+26*k≤u ∧ u≤f+39*k ∧ alarm (run x u) := by
  have z := ((Reel.Full.result v).2.2.2.1 h).2
  have a := (Column.time (prepared v)).mp (pair z)
  have u := z.1.1
  rw [show Reel.due v.length-1+2=Reel.due v.length+1 by omega] at a
  have e := ((result (prepared v)).1 _).mp a
  exact ⟨e.1,e.2,echo (prepared v) a⟩

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho
