import Rule30.TagRelayApexImprintBeam

/-! A fixed terminal matcher at sites −149961 through +28. The lead
only limits the number of certified prior source packets. There is
no time bound on receiver matching, rejection, or recovery. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Imprint.Station
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Serial (Edits)
set_option Elab.async false

variable {i : Nibble} {last k : Nat} {e : Edits}

theorem accepted (last : Nat) (i : Nibble) (a : Retry.Erasures e) (t : Nat) :
    Stamp.detector.fires (Wire.received last i e t) ↔ Retry.Live.Halts i ∧ e 0=none ∧
      ∃k,t=Beam.delay last+time k ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
  rw [←Retry.Live.correct]
  exact Imprint.accepted (Wire.link last i (t+149961)) (Beam.normal _) (regular _) a (by omega)

theorem all_ticks (last : Nat) (i : Nibble) (t : Nat) :
    Stamp.detector.fires (run (Wire.seed last i) t) ↔ Retry.Live.Halts i ∧
      ∃k,t=Beam.delay last+time k := by
  rw [←Retry.Live.correct]
  exact Imprint.ordinary (Wire.link last i (t+149961)) (Beam.normal _) (regular _) (by omega)

theorem emitted (i : Nibble) (t : Nat) (l : t≤time last) :
    Stamp.detector.fires (run (view (Wire.seed last i) (-↑(Beam.delay last))) t) ↔
      Retry.Live.Halts i ∧ ∃k,t=time k := by
  rw [←Imprint.all_ticks (Beam.ready i)]
  apply same
  intro j a _
  exact Wire.region _ _ _ _ (by rw [Beam.width,date];omega)

theorem reject (h : ¬Retry.Live.Halts i) (last : Nat) (e : Edits) (t : Nat) :
    ¬Stamp.detector.fires (Wire.received last i e t) := by
  have p := Beam.normal i
  rw [Bool.eq_false_iff.mpr (fun q => h ((Retry.Live.correct i).mp q))] at p
  exact Imprint.reject (Wire.link last i (t+149961)) p (regular _) e (by omega)

theorem one_loss (h : Retry.Live.Halts i) (last n t : Nat) :
    Stamp.detector.fires (Wire.received last i (Retry.miss n) t) ↔
      ∃k,t=Beam.delay last+time k ∧ k≠n :=
  Imprint.one_loss (Wire.link last i (t+149961)) (Wire.armed h) (regular _) n (by omega)

theorem recovered (h : Retry.Live.Halts i) (last n t : Nat) :
    Stamp.detector.fires (run (Wire.lost last i n) t) ↔ ∃k,t=3895641+2709795*k :=
  Imprint.recovered (Wire.link last i (Live.erasedAt n+t+149961))
    (Wire.armed h) (regular _) n (Nat.le_refl _)

theorem recurring (last : Nat) (i : Nibble) (l : Retry.Erasures e) (h : e 0=none)
    (p : ∀j,∃k,j≤k ∧ e (5*k+6)=none ∧ e (5*k+7)=none) :
    (∀u,∃t,u≤t ∧ Stamp.detector.fires (Wire.received last i e t)) ↔ Retry.Live.Halts i := by
  constructor
  · intro a
    obtain ⟨t,_,v⟩ := a 0
    exact ((accepted last i l _).mp v).1
  intro a u
  obtain ⟨j,q,w⟩ := p u
  exact ⟨Beam.delay last+time j,by unfold time;omega,
    (accepted last i l _).mpr ⟨a,h,j,rfl,w⟩⟩

theorem eventually (last : Nat) (i : Nibble) :
    Stamp.detector.eventually (Wire.seed last i) ↔ Retry.Live.Halts i := by
  constructor
  · rintro ⟨t,m⟩
    exact ((all_ticks last i _).mp m).1
  exact fun h => ⟨_,(all_ticks last i _).mpr ⟨h,0,rfl⟩⟩

end Rule30.TagRelay.Apex.Pin.Lamp.Imprint.Station
