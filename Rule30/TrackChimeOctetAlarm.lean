import Rule30.TrackChimeOctetBlock

/-! One fixed all-tick detector. While latched the receiver announces
at the first subslot of every even block, without a final retry. -/
namespace Rule30.TrackChime.Octet
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {x : Row} {u : Nat → Bool} {m n : Nat}

theorem retry (g : Armed x) (a : agrees x u) (e : Trio.scan u 0 n=3)
    (l : n≤m) (dense : Bool) : test count dense x (4194304*m+16671) := by
  rw [sensor g]
  exact ⟨4*m,by omega,by unfold idle;exact decide_eq_false (by omega),
    holds ((commute a n).trans e) (by omega)⟩

theorem alarm (g : Armed x) (a : agrees x u) (dense : Bool) :
    (∃t,test count dense x t) ↔ Trio.locked (Trio.trace u 0) := by
  rw [←Trio.recognized]
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨j,_,_,p⟩ := (sensor g _ _).mp v
    exact ⟨j,(commute a j).symm.trans (holds p (by omega))⟩
  rintro ⟨j,e⟩
  exact ⟨_,retry g a e (Nat.le_refl _) dense⟩

theorem forever (g : Armed x) (a : agrees x u) (dense : Bool) :
    (∃j,∀m,j≤m → test count dense x (4194304*m+16671)) ↔ Trio.locked (Trio.trace u 0) := by
  constructor
  · rintro ⟨j,h⟩
    exact (alarm g a dense).mp ⟨_,h j (Nat.le_refl _)⟩
  intro h
  obtain ⟨j,e⟩ := (Trio.recognized ..).mpr h
  exact ⟨j,fun _ l => retry g a e l _⟩

theorem actualAlarm (g : Armed x) (dense : Bool) :
    (∃t,test count dense x t) ↔ Trio.locked (Trio.trace (observed x) 0) :=
  alarm g (u:=observed x) (fun _ _ => rfl) _

end Rule30.TrackChime.Octet
