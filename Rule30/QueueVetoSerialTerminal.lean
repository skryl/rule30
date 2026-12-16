import Rule30.QueueVetoSerialClock

/-! A final, more westerly Flare terminal. It senses a later
retry at a fixed detector. Its own heartbeat is protected from
tick zero, including during all earlier internal receptions. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
open Rotor.Front.Pair.Compass.Queue.Flare

namespace Terminal

variable (b : Deck) (p : CTS.Program) (w : Word) (k L : Nat)

/-- The dummy intercept 436 makes the retry a multiple of 143.
The terminal's actual intercept is determined by translation. -/
def sample := retry 436 (Deck.budget p k L) k (b.residue p w k)
def t := 32*sample b p w k L+1
def tap := b.axis k+↑(t b p w k L)
def δ := Penta.Chorus.delta (t b p w k L) (t b p w k L) (tap b p w k L)
def build := mount (t b p w k L) b.x (t b p w k L) (tap b p w k L)
def translated := Beam.east (build b p w k L) (-δ b p w k L)

theorem valid : Slot (t b p w k L) (t b p w k L) := by
  refine ⟨Nat.le_refl _,?_⟩
  have z := (fits 436 (Deck.budget p k L) k (b.residue p w k)).2
  unfold cut at z
  rw [height] at z
  change (start 436 (Deck.budget p k L) k (b.residue p w k)+1)%26=1
  have e : start 436 (Deck.budget p k L) k (b.residue p w k)=32*sample b p w k L := rfl
  omega

theorem date : L<t b p w k L := by
  have z := (later 436 (Deck.budget p k L) k (b.residue p w k)).1
  have y : L≤Deck.budget p k L := Nat.le_add_right ..
  exact Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt y z)

theorem west : Base (build b p w k L) 13 51 :=
  (valid b p w k L).fits.exterior (Slot.cover ..) (Nat.zero_le _)

theorem westOne : Base (run (build b p w k L) 1) 13 90 :=
  (valid b p w k L).fits.exterior (Slot.cover ..) (by unfold t;omega : 1≤t b p w k L)

theorem lineUp : b.axis k+δ b p w k L=place (t b p w k L) (t b p w k L)-↑(t b p w k L) := by
  unfold δ Penta.Chorus.delta tap
  omega

theorem east : b.Above k (translated b p w k L) := by
  intro j h
  have u := Slot.retained (H:=t b p w k L) (t:=t b p w k L)
    b.x (tap b p w k L) 0 j (by unfold tap;omega)
  change build b p w k L (j+δ b p w k L)=b.x j at u
  unfold translated Beam.east
  rwa [Int.sub_neg]

theorem sourceBit :
    run b.x (t b p w k L) (tap b p w k L)=b.c.row (b.reading p w k) (b.c.tap (rank k)) := by
  have e : t b p w k L=1+32*sample b p w k L := by unfold t;omega
  rw [tap,Deck.axis,Int.add_comm b.z,e,←b.literal]
  unfold sample retry
  rw [previous]
  have z := previous b.c k (b.reading p w k%period k) (b.reading p w k/period k)
  rw [Nat.mod_add_div] at z
  exact z.symm

theorem raw (a : b.At w) (h : line p w k≠[]) :
    run b.x (t b p w k L) (tap b p w k L)=true ↔ (line p w k).head?=some true := by
  have z := (b.value p w k L).symm.trans (b.head p w k L a h)
  rw [sourceBit,z]
  cases (line p w k).head? with
  | none => decide
  | some v => cases v <;> decide

theorem detects (a : b.At w) (h : line p w k≠[]) :
    Column.detects (build b p w k L) ↔ (line p w k).head?=some true :=
  ((valid b p w k L).detects _ _).trans (raw b p w k L a h)

theorem moment (a : b.At w) (h : line p w k≠[]) (u : Nat) :
    Column.Heartbeat.breaks (build b p w k L) u ↔
      (line p w k).head?=some true ∧ deadline (t b p w k L)=u := by
  rw [build,(valid b p w k L).pulse,raw b p w k L a h]

theorem vetoed :
    Column.detects (veto (build b p w k L) (t b p w k L) (place (t b p w k L) (t b p w k L))) ↔
      ¬Column.detects (build b p w k L) := (valid b p w k L).flipped _ _

end Terminal

end Rule30.QueueVeto.Serial
