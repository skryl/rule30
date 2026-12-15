import Rule30.ForwardLoomOrchardInputs

/-! Precedence follows from the local assignments. Neither mask
is allowed to suppress or select a job of the other mask. -/
namespace Rule30.ForwardLoom.Orchard
open Watched.Control.Seven.Edge.Sound.Port (West)
open Beacon (schedule Entry Preset epoch date)

variable {N d a b i j : Nat} {v : Bool}

theorem atSlot (l : j<width N d) :
    schedule (slots N d a b) j=merge (left N d a) (right N d b) j := by
  rw [schedule,slots,List.getElem?_append_left (by rw [sheetSize];exact l),
    List.getElem?_eq_getElem (by rw [sheetSize];exact l)]
  simp [sheet]

theorem entry (l : i<width N d) (p : merge (left N d a) (right N d b) i=some v) :
    Entry (install N d a b) i (some v) := by
  have h : i≤(slots N d a b).length := by rw [slots,List.length_append,sheetSize];omega
  have q := Beacon.present h
  rw [atSlot l,p] at q
  exact q

theorem pick (l : i<width N d) (p : merge (left N d a) (right N d b) i=some v)
    (q : ∀j<i,merge (left N d a) (right N d b) j=none) :
    Preset (install N d a b) i v := by
  have h : i≤(slots N d a b).length := by rw [slots,List.length_append,sheetSize];omega
  have r : ∀j<i,schedule (slots N d a b) j=none :=
    fun j e => (atSlot (Nat.lt_trans e l)).trans (q j e)
  exact ⟨West.trans (Beacon.past r) ((Beacon.encoded _).trim (Beacon.monotone (by omega))),
    entry l p⟩

theorem marked (u : a<N) (d b : Nat) :
    Entry (install N d a b) (left N d a) (some true) := by
  apply entry (by unfold left width;omega)
  simp [merge]

theorem empty (v : b<N) (d a : Nat) :
    Entry (install N d a b) (right N d b) (some false) := by
  apply entry (by unfold right width;omega)
  simp [merge,show right N d b≠left N d a by unfold right left;omega]

theorem positive (u : a<N) (q : a≤b) (d : Nat) :
    Preset (install N d a b) (left N d a) true := by
  apply pick (by unfold left width;omega) (by simp [merge])
  intro j h
  unfold merge left right at *
  rw [if_neg (by omega),if_neg (by omega)]

theorem negative (v : b<N) (q : b<a) (d : Nat) :
    Preset (install N d a b) (right N d b) false := by
  apply pick (by unfold right width;omega)
    (by simp [merge,show right N d b≠left N d a by unfold right left;omega])
  intro j h
  unfold merge left right at *
  rw [if_neg (by omega),if_neg (by omega)]

theorem distinct (h : i<j) : date i<date j := by
  have e := Beacon.monotone (Nat.le_of_lt h)
  unfold Beacon.cut Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.origin at e
  unfold date Beacon.depth
  omega

theorem finished (N d a b : Nat) (h : i≤(slots N d a b).length) :
    epoch i+98<date (left N d a) := by
  rw [slotCount] at h
  unfold epoch date Beacon.depth left
  omega

end Rule30.ForwardLoom.Orchard
