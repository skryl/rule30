import Rule30.CompassBellCrestTempoFieldCarryPealTiming

/-! The fixed-exterior version preserves all pairs up to and
including an arbitrary number of recurring tests, on both outcomes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
open Pulse (Word)
open Recur


open Rule30.HiddenTile (Strip)
open Recur.Tag (reports)

variable {w : Word} {d k : Nat}

theorem strip (h : k≤(deck w).length+d) :
    Strip (run (fixed w d) (period*k+1100)) (-1100) 488
      (image (Chime.current (deck w) k) (Chime.menu (deck w) k)) := by
  obtain ⟨g,z⟩ := Chime.loaded (deck w)
  obtain ⟨u,l⟩ := g.live k
  have q := (Recur.start u.covered).arrive.2
  rw [l,z] at q
  intro i hi
  rw [cone _ _ _ _ (by unfold radius period;omega),seed,run_add]
  exact q i hi

theorem contacts (h : k≤(deck w).length+d) :
    Contacts (run (fixed w d) (period*k+1100)) (-1100)
      (Chime.current (deck w) k) (Chime.menu (deck w) k) := Carry.contacts (strip h)

theorem replyAt (h : k≤(deck w).length+d) :
    reply (fixed w d) k=reply (seed w) k := by
  rw [reply,reply,Recur.gate,Recur.gate,cone _ _ _ _ (by unfold radius period;omega)]

theorem markAt (h : k≤(deck w).length+d) :
    mark (fixed w d) k=true ↔
      marked w (Chime.date (deck w) k+1) := by
  have e := Carry.date (Recur.gate (seed w) k 0)
  have p : reply (seed w) k=period*k+1100+delay (Recur.gate (seed w) k 0) := rfl
  rw [mark,replyAt h,cone _ _ _ _ (by unfold radius period at *;omega)]
  exact Chime.sample (deck w) k

theorem reportAt (h : k≤(deck w).length+d) :
    reports (fixed w d) (Chime.finish k) ↔ mark (fixed w d) k=true := by
  rw [retainedReports _ _ _ (by unfold Chime.finish reaches radius period;omega),
    seed,Chime.completes,markAt h]
  constructor
  · rintro ⟨i,e,q⟩
    rw [show i=k by unfold Chime.finish period at e;omega] at q
    exact (Chime.sample _ _).mp q
  exact fun g => ⟨k,rfl,(Chime.sample _ _).mpr g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
