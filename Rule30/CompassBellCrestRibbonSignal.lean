import Rule30.CompassBellCrestRibbonMount

/-!
The fixed four-site detector is exact on every binary input tape
for the three-appendant table. The proof compares the first test
in the initial list to the first discrepancy seen by Rule 30.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (target atStep)
open Relay (anchor Cell FirstMark alarm literal alarmTime)

variable {w : Word} {i : Nat}

theorem called (f : Fault (layout w) i) :
    Cell (board w) (anchor i) (data w i).1 (data w i).2 := by
  have q := f.inside
  have b := width w
  exact selected w i (by unfold size;omega) f.2

theorem discrepancy (f : Fault (layout w) i) :
    ((data w i).1 || !(data w i).2)=true := by
  have h : data w i≠normal := f.1
  generalize data w i=z at *
  rcases z with ⟨b,c⟩
  cases b <;> cases c <;> simp_all [normal]

theorem fired (f : Fault (layout w) i) :
    first (board w) (40+286*i) := (called f).report (discrepancy f)

theorem silent (e : Clean (layout w)) : ¬rings (board w) :=
  (shielded w e).1.silent (shielded w e).2

theorem exact (w : Word) (t : Nat) :
    first (code.row w) t ↔ ∃ j, FirstMark w j ∧ t=alarmTime j := by
  rw [encoded]
  rcases all w with ⟨h,e⟩|⟨i,m,f⟩
  · apply iff_of_false (fun q => silent e q.rings)
    rintro ⟨j,g,_⟩
    exact h j g.2
  have q := fired f
  have r : alarmTime (3*i+1)=40+286*i := by unfold alarmTime;omega
  rw [←r] at q
  constructor
  · exact fun g => ⟨_,m,g.unique q⟩
  rintro ⟨j,g,rfl⟩
  rcases Nat.lt_trichotomy j (3*i+1) with d|d|d
  · exact False.elim ((m.1 j d).2 g.2)
  · rwa [d]
  exact False.elim ((g.1 _ d).2 m.2)

theorem intrinsic (w : Word) :
    alarm.eventually (code.row w) ↔
    Halts CTS.next target.marked (Queue.Flare.Relay.start w) := by
  rw [encoded]
  rcases all w with ⟨h,e⟩|⟨i,m,f⟩
  · apply iff_of_false
    · rintro ⟨t,u⟩
      exact silent e ⟨t,(literal _).mp u⟩
    rintro ⟨j,g⟩
    exact h j g
  exact iff_of_true ⟨_,(literal _).mpr (fired f).1⟩ ⟨_,m.2⟩

theorem bounded (w : Word) (t : Nat) (f : first (code.row w) t) :
    t≤40+286*(w.length+1) := by
  rw [encoded] at f
  rcases all w with ⟨_,e⟩|⟨i,_,g⟩
  · exact False.elim (silent e f.rings)
  have q := width w
  have r := g.inside
  rw [f.unique (fired g)]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
