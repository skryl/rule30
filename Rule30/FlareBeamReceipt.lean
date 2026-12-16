import Rule30.FlareBeamLaunch

/-! Exact grid dates from a real command, including arbitrary generated ranks. The appointment and its translation depend on the chosen command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

open HiddenTile.Ivy.Fifo (Word)
open TrackLanding (Slot)
variable {P w : Word} {H : Prop} {s : Slot}

def phase124 (P w : Word) (i : Nat) (s : Slot) :=
  (38+place P w i s+39*↑(TrackLanding.date P w i s))%143 == 124

def choose (P w : Word) (i : Nat) : Slot :=
  ((List.finRange 143).find? (phase124 P w i)).getD 0

theorem correct (h : Latch.Emitter P w H) (i : Nat) :
    Fits (TrackLanding.date P w i (choose P w i)) (place P w i (choose P w i)) := by
  obtain ⟨s,r,q⟩ := aligned h i
  have p : phase124 P w i s=true := beq_iff_eq.mpr q
  have g : phase124 P w i (choose P w i)=true := by
    rw [choose]
    cases e : (List.finRange 143).find? (phase124 P w i) with
    | none =>
      have z := List.find?_eq_none.mp e s (by
        refine List.mem_iff_getElem.mpr ⟨s.val,by simp,?_⟩
        rw [List.getElem_finRange];rfl)
      simp [p] at z
    | some d => exact List.find?_some e
  exact ⟨by have := room h i (choose P w i);omega,beq_iff_eq.mp g⟩

def receiver (P w : Word) (i : Nat) := mount P w i (choose P w i)
def atSite (P w : Word) (i : Nat) := place P w i (choose P w i)
def atTick (P w : Word) (i : Nat) := TrackLanding.date P w i (choose P w i)
def due (P w : Word) (i : Nat) := TrackLanding.target P w i (choose P w i)

theorem actual (h : Latch.Emitter P w H) (i : Nat) :
    Quiet.Beam (receiver P w i) (atTick P w i) (atSite P w i) (TrackTriplet.stream P w i) 5 :=
  beam (live h i _)

theorem toggled (h : Latch.Emitter P w H) (i : Nat) :
    Column.detects (Quiet.Beam.veto (receiver P w i) (atTick P w i) (atSite P w i)) ↔
    ¬Column.detects (receiver P w i) := by
  have f : Fits (atTick P w i) (atSite P w i) := correct h i
  have l : 143<atSite P w i := by
    unfold atSite
    have := room h i (choose P w i)
    omega
  have c : Cover (receiver P w i) (atTick P w i) (atSite P w i) := holds _ _ _
  rw [veto f l (actual h i) c (by decide),listen f l (actual h i) c (by decide)]
  exact not_congr (alarm f (live h i _) (by decide)).symm

theorem silent (h : Latch.Emitter P w H) (e : TrackTriplet.stream P w i=false) :
    Column.Heartbeat.intact (receiver P w i) := by
  have z := live h i (choose P w i)
  rw [e] at z
  exact closed (correct h i) z (by decide)

theorem arrived (h : Latch.Emitter P w H) (e : TrackTriplet.stream P w i=true) :
    Column.initialPair (receiver P w i) (due P w i-1) ∧
    Column.Heartbeat.breaks (receiver P w i) (due P w i) := by
  have z := live h i (choose P w i)
  rw [e] at z
  have q := sent (correct h i) z (by decide)
  rw [due,←date_eq h,show ∀a : Nat,a-1-1=a-2 by intro a;omega]
  exact q

theorem pulse (h : Latch.Emitter P w H) (i t : Nat) :
    Column.Heartbeat.breaks (receiver P w i) t ↔
    TrackTriplet.stream P w i=true ∧ due P w i=t := by
  constructor
  · intro q
    have g : Armed (receiver P w i) (site 0) := (correct h i).ready (holds _ _ _)
    have v := (Column.Heartbeat.first_miss g).mp q
    have u : TrackTriplet.stream P w i=true := by
      apply (alarm (correct h i) (live h i _) (by decide)).mp
      exact (Column.equivalence g).mpr v.rings
    have e := (Column.Heartbeat.first_miss g).mp (arrived h u).2
    exact ⟨u,Nat.add_right_cancel (e.unique v)⟩
  rintro ⟨u,rfl⟩
  exact (arrived h u).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
