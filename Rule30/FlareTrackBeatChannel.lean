import Rule30.FlareTrackBeatPort

/-! A sender supplies one spatial word on each mark. The reaching event is determined by the station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.TrackPort
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false
variable {x : Row} {m t i : Nat}

/-- A sender's interface on an ordinary Rule 30 orbit. Before release,
every indicated packet reaches the station. On the other ticks only
the two exposed samples need to remain clean. -/
def supplies (x : Row) (m : Nat) (s : Nat → Prop) :=
  installed x m ∧ ∀ t,(∀ i<t,clear x m i) →
    (s t → packet x m t) ∧ (¬s t → clear x m t)

variable {s : Nat → Prop}

theorem packet.valid (f : packet x m t) (r : t%11≠10) : clear x m t :=
  ⟨fun _ => f.bits.1,fun e => False.elim (r e)⟩

theorem holds (h : supplies x m s) (e : ∀i<t,s i → i%11≠10) :
    ∀i<t,clear x m i := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have a := h.2 i (fun j hj => ih _ hj (by omega))
    by_cases b : s i
    · exact (a.1 b).valid (e i hi b)
    exact a.2 b

theorem result (h : supplies x m s) (e : s t) (q : t%11=10)
    (b : ∀i<t,s i → i%11≠10) :
    Column.initialPair x (t+182+286*m) ∧ Column.Heartbeat.breaks x (t+183+286*m) :=
  detected ((h.2 t (holds h b)).1 e) q h.1 (holds h b)

theorem alarm (h : supplies x m s) : rings x ↔ ∃t,s t ∧ t%11=10 := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro f
    exact quiet h.1 (holds h (fun i _ e b => f ⟨i,e,b⟩)) g
  rintro ⟨t,g⟩
  induction t using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : ∃ j,j<i ∧ s j ∧ j%11=10
    · obtain ⟨j,r,w⟩ := b;exact ih j r w
    have f := holds h (t:=i) (fun j u v q => b ⟨j,u,v,q⟩)
    exact (caught ((h.2 i f).1 g.1) g.2 h.1 f).rings

theorem localAlarm (h : supplies x m s) :
    Column.detects x ↔ ∃t,s t ∧ t%11=10 :=
  (Column.equivalence h.1.armed).trans (alarm h)

theorem missedHigh (h : supplies x m s) :
    (∃ t,Column.Heartbeat.lost x t) ↔ ∃t,s t ∧ t%11=10 :=
  (Column.Heartbeat.event h.1.armed).trans (alarm h)

theorem permanent (h : supplies x m s) :
    Column.Heartbeat.intact x ↔ ¬∃t,s t ∧ t%11=10 := by
  rw [Column.Heartbeat.exact_clock h.1.armed,alarm h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.TrackPort
