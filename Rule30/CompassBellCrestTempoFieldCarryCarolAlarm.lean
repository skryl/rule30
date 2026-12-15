import Rule30.CompassBellCrestTempoFieldCarryCarolStream

/-! The first emitting slot and all prior silent slots determine the first failure. All higher slots and the final extent can be arbitrary. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Watched.Control (First)
open Watched.Control.Seven.Edge.Sound (Break Rings Failed alarmBit failure)
open Watched.Control.Seven.Edge.Sound.Port (Clear sample test necessary ordinaryWall)

def date (j : Nat) := time j+1169+1677*depth (slot j)
def count (j : Nat) := 88+8*slot j+129*depth (slot j)

variable {s : Nat → Bool} {j i : Nat} {x : Row} {b : Bool}

theorem Band.hot (a : Band x j true) :
    West (Canal.Chime.board (distance j) true) (run x (time j)) (place j+1800) := a.load

theorem Band.signal (a : Band x j true) : Beacon.Sent (run x (time j)) (slot j) 1168 := by
  obtain ⟨r,p⟩ := Canal.Chime.packet (distance j)
  rw [position] at r p
  exact Beacon.advance ((a.hot.trim (by unfold place;omega)).trace r)
    (p.copy ((a.hot.move 1168).trim (by unfold place;omega)))

theorem Band.arrival (a : Band x j true) : First x (date j-1) := by
  obtain ⟨u,v⟩ := a.signal.1
  have h : date j-1=time j+Beacon.lag (slot j) 1168 := by unfold date Beacon.lag;omega
  rw [h]
  refine ⟨by rw [run_add];exact u,?_⟩
  intro i l
  by_cases q : i<time j
  · exact Beacon.Past.silent a.before (by unfold time at q;omega)
  rw [show i=time j+(i-time j) by omega,run_add]
  exact v _ (by omega)

theorem Band.report (a : Band x j true) : Break x (date j) := by
  have p := failure (Beacon.Past.lower a.before) a.arrival
    (by unfold date time epoch;omega) (by unfold date;omega)
  rwa [show date j-1+1=date j by unfold date;omega] at p

theorem Band.trials (a : Band x j true) : Clear x (count j) ∧ sample x (count j)=false := by
  apply necessary (Beacon.Past.armed a.before)
  rw [show test (count j)+8=date j by unfold test count date time epoch;omega]
  exact a.report

theorem Leads.band (h : Leads s j) : Band (row s) j true := by
  rw [←h.2];exact Carol.band h.1

theorem allLow (q : ∀i,s i=false) : row s=base := by
  have a (n : Nat) : enabled s n=false := by simp [enabled,q]
  funext i
  simp [row,a]

theorem classify (s : Nat → Bool) :
    (∃j,Leads s j ∧ Break (row s) (date j)) ∨ ((∀i,s i=false) ∧ Rings (row s)) := by
  by_cases h : ∃j,s j=true
  · obtain ⟨j,q⟩ := Flare.Carry.Clave.leastHigh h
    exact Or.inl ⟨j,q,(Leads.band q).report⟩
  have q (i : Nat) : s i=false := Bool.eq_false_iff.mpr (fun b => h ⟨i,b⟩)
  exact Or.inr ⟨q,by rw [allLow q];exact ordinaryWall.2.1⟩

theorem stream (s : Nat → Bool) :
    (alarmBit.eventually (row s) ↔ ∃j,s j=true) ∧ (Failed (row s) ↔ ∃j,s j=true) := by
  rcases classify s with ⟨j,q,p⟩|⟨q,p⟩
  · exact ⟨iff_of_true ⟨_,p.first.1⟩ ⟨j,q.2⟩,iff_of_true p.failed ⟨j,q.2⟩⟩
  have a : ¬∃j,s j=true := by simp [q]
  exact ⟨iff_of_false p.safe.1 a,iff_of_false p.safe.2 a⟩

end Rule30.ForwardLoom.Carol
