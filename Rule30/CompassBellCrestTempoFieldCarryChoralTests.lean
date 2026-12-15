import Rule30.CompassBellCrestTempoFieldCarryChoralEncoding

/-! All requested pairs survive the cut, including later recurring tests. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile (Strip)
open Recur.Tag (reports)
open Peal (Start deck radius reaches report)

variable {w : Word} {d k n : Nat}

theorem strip (h : k≤(deck w).length+d) :
    Strip (run (fixed w d) (period*k+8614)) (-8614) 488
      (image (Chime.current (deck w) k) (Chime.menu (deck w) k)) := by
  obtain ⟨g,z⟩ := loaded (deck w)
  have q := g.aperture k
  rw [z] at q
  intro i hi
  rw [cone _ _ _ _ (by unfold radius period;omega)]
  exact q i hi

theorem contacts (h : k≤(deck w).length+d) :
    Contacts (run (fixed w d) (period*k+8614)) (-8614)
      (Chime.current (deck w) k) (Chime.menu (deck w) k) := Carry.contacts (strip h)

theorem secondAt (h : k≤(deck w).length+d) :
    second (fixed w d) k=second (programRow w) k := by
  rw [second,second,Recur.gate,Recur.gate,cone _ _ _ _ (by unfold radius period;omega)]

theorem markAt (h : k≤(deck w).length+d) :
    raw (fixed w d) k=true ↔
      Peal.marked w (Chime.date (deck w) k+1) := by
  have e := Carry.date (Recur.gate (programRow w) k 0)
  have p : second (programRow w) k=period*k+8614+delay (Recur.gate (programRow w) k 0) := rfl
  rw [raw,secondAt h,cone _ _ _ _ (by unfold radius period at *;omega)]
  exact marked (deck w) k

theorem reportAt (h : k≤(deck w).length+d) :
    reports (fixed w d) (Chime.finish k) ↔ raw (fixed w d) k=true := by
  rw [retainedReports _ _ _ (by unfold Chime.finish reaches radius period;omega),
    programRow,sameReports,Chime.completes,markAt h]
  constructor
  · rintro ⟨i,e,q⟩
    rw [show i=k by unfold Chime.finish period at e;omega] at q
    exact (Chime.sample _ _).mp q
  exact fun g => ⟨k,rfl,(Chime.sample _ _).mpr g⟩


theorem dates (h : Start w n) (d : Nat) :
    Peal.initialMark w (Peal.stamp w.length n) ∧
      run (fixed w d) (contact n) (-8580)=true ∧
      firstLoss (fixed w d) (contact n+101) ∧
      report (fixed w d) (contact n+31904) := by
  have f := exactAt h d
  rw [←h.stamp,←(timing n).1,show contact n+31904=Peal.alert n by
    unfold contact Peal.alert;omega]
  exact ⟨h.source,f.2.1,f.1,f.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
