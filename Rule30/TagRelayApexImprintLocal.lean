import Rule30.TagRelayApexImprintLink

/-! A simultaneous start signal on the original tag board. The
nonhalting control is protected against every receiver substitution.
Cutting the final append on initial 011 gives the entire alarm train. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Imprint
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Line (Sender Link)
open Serial (Edits)
set_option Elab.async false

theorem localLink {r : Nat → Row} {b : Bool} (s : Sender r b) (w : Nat) :
    Link r r 0 w := by
  constructor
  · simpa using s.clear
  · intro t _ _ j _
    rw [Nat.zero_add]
  intro t
  rw [Nat.zero_add,s.onward]

theorem localSensor {x : Row} {i : Nibble} (g : Ready x Live.west i)
    (e : Edits) (t : Nat) :
    Stamp.detector.fires (Live.runWith x e t) ↔ test (Live.runWith x e) true (t+2109) := by
  by_cases p : t<662650
  · refine iff_of_false ?_ ?_
    · rw [Live.runWith,if_pos p]
      intro m
      obtain ⟨_,k,a⟩ := (Live.all_ticks g true _).mp (Stamp.dense m)
      omega
    intro v
    obtain ⟨k,a,_⟩ := (Live.reports g _ _ _).mp v
    rw [Live.formula] at a
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  rw [Live.later,Imprint.exact (Live.connected g),Nat.add_assoc,shift (Live.later x e)]

variable {x : Row} {i : Nibble} {e : Edits}

theorem auth (g : Ready x Live.west i) (e : Edits) (t : Nat) :
    Stamp.detector.fires (Live.runWith x e t) ↔ Retry.Live.Halts i ∧ (e 0).getD true=true ∧
      ∃k,t=time k ∧ Retry.block (Retry.delivered (Live.source x) e) (k+1)=Retry.flag := by
  rw [localSensor g,Live.auth g]
  simp only [date,Nat.add_right_cancel_iff]

theorem arrivals (g : Ready x Live.west i) (l : Retry.Erasures e) (t : Nat) :
    Stamp.detector.fires (Live.runWith x e t) ↔ Retry.Live.Halts i ∧ e 0=none ∧
      ∃k,t=time k ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
  rw [localSensor g,Live.accepted g l]
  simp only [date,Nat.add_right_cancel_iff]

theorem all_ticks (g : Ready x Live.west i) (t : Nat) :
    Stamp.detector.fires (run x t) ↔ Retry.Live.Halts i ∧ ∃k,t=time k := by
  have h : Retry.Erasures Serial.quiet := fun _ => by simp [Serial.quiet]
  rw [←Live.ordinary,arrivals g h]
  simp [Serial.quiet]

theorem missed (g : Ready x Live.west i) (h : Retry.Live.Halts i) (n t : Nat) :
    Stamp.detector.fires (Live.runWith x (Retry.miss n) t) ↔ ∃k,t=time k ∧ k≠n := by
  rw [localSensor g,Live.one_loss g h]
  simp only [date,Nat.add_right_cancel_iff]

theorem restored (g : Ready x Live.west i) (h : Retry.Live.Halts i) (n t : Nat) :
    Stamp.detector.fires (run (Live.dropped x n) t) ↔ ∃k,t=3895641+2709795*k := by
  rw [←Live.after g h,localSensor g,Nat.add_assoc,shift (Live.after g h n),Lamp.ordinary,
      Live.recovered g h]
  apply exists_congr
  intro k
  omega

theorem changed : Sound Beam.changed := by
  intro t m
  by_cases p : t<103892
  · have a : Beam.changed t=run (Beam.board 3) t := if_pos p
    rw [a,all_ticks (Beam.ready 3),←Retry.Live.correct,
      show Retry.Live.result 3=false by decide +kernel] at m
    simp at m
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  apply implies m
  intro k
  rw [Beam.changed,Nat.add_assoc,Live.resume,Live.resume,run_add]

theorem switches (e : Edits) (t : Nat) :
    ¬Stamp.detector.fires (Live.runWith (Beam.board 3) e t) ∧
    (Stamp.detector.fires (Beam.changed t) ↔ ∃k,t=time k) := by
  have p := ordinary (localLink Beam.branch (t+149961)) Beam.branch changed
    (t:=t) (by omega)
  rw [auth (Beam.ready 3),←Retry.Live.correct,show Retry.Live.result 3=false by decide +kernel,p]
  simp

end Rule30.TagRelay.Apex.Pin.Lamp.Imprint
