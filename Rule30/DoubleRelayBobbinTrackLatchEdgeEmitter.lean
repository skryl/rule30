import Rule30.DoubleRelayBobbinTrackLatchEdge

/-! Any nonempty simulation carries the singleton criterion across
both physical readouts, including the retry and loss statements. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} {c : Controller α} {P : Word} {R : List α → Word → Prop}
  {w : List α} {v : Word} {H : Prop}

theorem of_unit (ne : v≠[])
    (unit : (∃k,((machine P).state (false,v) k).2.length=1) ↔ H) :
    Emitter P v H := by
  have single : (∃k,(machine P).state (false,v) k=(false,[false])) ↔ H := by
    constructor
    · rintro ⟨k,a⟩
      exact unit.mp ⟨k,by rw [a];rfl⟩
    intro h
    obtain ⟨k,a⟩ := unit.mpr h
    obtain ⟨u,b⟩ := to_seed _ _ a
    exact ⟨k+u,by rw [Weave.Machine.advance];exact b⟩
  have fired : (∃j,Triple (initial P v) j) ↔ H :=
    (occurs _ (false,v) ne).trans unit
  have seen : (∃n,Sensor.visible P v n) ↔ H := (Contact.registered _ _).trans single
  have careful (r keep : Nat → Bool) := report_alarm r keep
  have no_false (retry : Nat → Nat) (keep : Nat → Bool) (j : Nat)
      (e : Alarm (report (read P v retry) keep) j) : H :=
    fired.mp ⟨j,(physical_alarm _ _ retry _).mp ((careful _ _ _).mp e).1⟩
  refine ⟨forever _ (false,v) ne,single,fired,
    fun h => periodic _ _ (unit.mpr h),seen,?_,?_,?_,?_,no_false⟩
  · rw [←seen]
    constructor
    · rintro ⟨n,h⟩
      exact ⟨_,(h 0).mpr rfl⟩
    rintro ⟨n,h⟩
    exact ⟨n,Sensor.cadence h⟩
  · intro k
    rw [←seen]
    constructor
    · rintro ⟨n,t,_,_,h⟩
      exact ⟨n,t,h⟩
    rintro ⟨n,h⟩
    obtain ⟨t,e⟩ := (Sensor.cadence h (40*k)).mpr (by omega)
    exact ⟨_,t,by omega,(Contact.geometry _ _ e).1,e⟩
  · constructor
    · rintro ⟨t,e⟩
      exact fired.mp ⟨t+0,(physical_alarm _ _ (fun _ => 0) _).mp ((e (fun _ => 0) 0).2.mpr rfl)⟩
    exact fun h => arrival P v (unit.mpr h)
  · intro retry keep fair n
    constructor
    · rintro ⟨j,_,g⟩
      exact no_false retry keep j g
    intro h
    obtain ⟨t,f⟩ := arrival P v (unit.mpr h)
    obtain ⟨j,l,e⟩ := fair (t+n)
    obtain ⟨k,u,z,r⟩ := full_window [] (j-t)
    rw [triple_iff] at r
    refine ⟨t+k,by omega,(report_alarm _ _ _).mpr ⟨(f retry k).2.mpr r,?_⟩⟩
    exact ⟨e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)⟩

theorem emitter (p : Simulation c P R)
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (rel : R w v) (ne : v≠[]) (e : Halts (Track.step c) (·=[]) w ↔ H) :
    Emitter P v H := by
  apply of_unit ne
  rw [←e]
  constructor
  · rintro ⟨k,f⟩
    exact p.sound safe rel k f
  intro h
  obtain ⟨k,f⟩ := p.complete safe rel h
  exact ⟨k+2*0,by rw [f];rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
