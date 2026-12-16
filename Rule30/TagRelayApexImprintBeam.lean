import Rule30.TagRelayApexImprintLocal

/-! The literal word translates to the selected finite-horizon
station. The original source edit crosses the whole delay line.
One more physical change can erase a transmitted high there. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Imprint.Broadcast
open HiddenTile.Fir (view view_run)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Serial (Edits)
open Line (Sender)
set_option Elab.async false

variable {r : Nat → Row} {b : Bool} {last t : Nat} {e : Edits}

def horizon (last : Nat) := Beam.delay last+time last

theorem bound (h : t≤horizon last) : t-Beam.delay last+149961≤Beam.width last := by
  unfold horizon at h
  rw [Beam.width,date]
  omega

theorem sound (s : Sender r b) (last : Nat) : Sound (Beam.station r last) := by
  intro t m
  by_cases p : t<120972
  · apply False.elim
    apply quiet _ m
    intro j l
    apply (Beam.listen s last).clear
    have a : Beam.width last+43<Beam.delay last := Beam.far _
    rw [Beam.width,date] at a
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  apply implies m
  intro k
  rw [Beam.station,Beam.remote,Beam.remote,Nat.add_assoc,s.live,s.live,run_add,view_run]

theorem accepted (s : Sender r b) (a : Retry.Erasures e) (h : t≤horizon last) :
    Stamp.detector.fires (Beam.received r last e t) ↔ b=true ∧ e 0=none ∧
      ∃k,t=Beam.delay last+time k ∧ e (5*k+6)=none ∧ e (5*k+7)=none :=
  Imprint.accepted (Beam.listen s _) s (sound s _) a (bound h)

theorem all_ticks (i : Nibble) (h : t≤horizon last) :
    Stamp.detector.fires (view (run (Beam.board i) t) ↑(Beam.delay last)) ↔
      Retry.Live.Halts i ∧ ∃k,t=Beam.delay last+time k := by
  rw [←Retry.Live.correct]
  exact Imprint.ordinary (Beam.listen (Beam.normal i) _) (Beam.normal i)
    (sound (Beam.normal i) _) (bound h)

theorem switches (e : Edits) (h : t≤horizon last) :
    ¬Stamp.detector.fires (Beam.received (run (Beam.board 3)) last e t) ∧
    (Stamp.detector.fires (Beam.station Beam.changed last t) ↔
      ∃k,t=Beam.delay last+time k) := by
  have z := Beam.normal 3
  rw [show Retry.Live.result 3=false by decide +kernel] at z
  have p := Imprint.ordinary (Beam.listen Beam.branch _) Beam.branch
    (sound Beam.branch _) (bound h)
  exact ⟨Imprint.reject (Beam.listen z _) z (sound z _) e (bound h),by simpa using p⟩

theorem one_loss (s : Sender r true) (n : Nat) (h : t≤horizon last) :
    Stamp.detector.fires (Beam.received r last (Retry.miss n) t) ↔
      ∃k,t=Beam.delay last+time k ∧ k≠n :=
  Imprint.one_loss (Beam.listen s _) s (sound s _) _ (bound h)

theorem recovered (s : Sender r true) (n : Nat)
    (h : Line.arrival (Beam.delay last) n+t≤horizon last) :
    Stamp.detector.fires (view (run (Beam.drop r last n) t) ↑(Beam.delay last)) ↔
      ∃k,t=3895641+2709795*k := by
  rw [←view_run,Beam.shifted]
  exact Imprint.recovered (Beam.listen s _) s (sound s _) n
    (by have := bound h;unfold Line.arrival at this;omega)

theorem physical : ∃e : Encoding,∀i : Nibble,∀last t : Nat,t≤horizon last →
    (Stamp.detector.fires (view (run (e.row (Tag.tape i)) t) ↑(Beam.delay last)) ↔
      Retry.Live.Halts i ∧ ∃k,t=Beam.delay last+time k) := by
  obtain ⟨e,h⟩ := Beam.encoding
  exact ⟨e,fun i _ _ z => by rw [h];exact all_ticks i z⟩

end Rule30.TagRelay.Apex.Pin.Lamp.Imprint.Broadcast
