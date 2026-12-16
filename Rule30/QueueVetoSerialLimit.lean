import Rule30.QueueVetoSerialTower

/-! A single row with infinitely many genuine contacts. Its
western tail is not assumed periodic. The windows leave gaps. -/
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

namespace Setup

variable (a : Setup) {i n : Nat}

def index (j : Nat) := a.command (a.stage j)
def startAt (j : Nat) := a.openAt (a.stage j)
def heightAt (j : Nat) := a.size (a.stage j)
def positive (j : Nat) := (line a.p a.w (a.index j)).head?=some true

theorem order (l : i≤n) : (a.stage i).limit≤(a.stage n).limit ∧ a.index i≤a.index n := by
  induction l with
  | refl => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @step n l ih =>
    have z := a.growth (a.stage n)
    exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt z.1), Nat.le_trans ih.2 (Nat.le_of_lt z.2)⟩

theorem chain (l : i≤n) : (a.stage i).deck.Extends (a.index i) (a.stage n).deck ∧
    Preserves (a.stage n).deck.x (a.stage i).deck.x (a.stage i).limit := by
  induction l with
  | refl => exact ⟨Deck.Extends.identity _ _,Preserves.refl _ _⟩
  | @step n l ih =>
    have h := a.order l
    have z := a.step (a.stage n)
    exact ⟨ih.1.trans z.1 h.2,(z.2.shrink h.1).trans ih.2⟩

theorem calendar (j : Nat) : j≤(a.stage j).limit ∧ (a.stage j).limit<a.index j ∧
    a.index j<a.startAt j ∧ finish (a.startAt j) (a.heightAt j)≤(a.stage (j+1)).limit :=
  ⟨a.advances j,(a.rankAfter _).1,a.early _,a.horizon _⟩

theorem window (j : Nat) :
    Record (a.stage (j+1)).deck.x (a.startAt j) (a.heightAt j) (a.positive j) :=
  (a.stage j).deck.fresh _ _ _ _ (a.prepared _) (a.live _)

theorem past (l : i<n) :
    Record (a.stage n).deck.x (a.startAt i) (a.heightAt i) (a.positive i) :=
  ((a.chain (Nat.succ_le_of_lt l)).2.shrink (a.horizon _)).copy (a.window i)

/-- Every initial cell stabilizes after an explicitly bounded stage. -/
def ocean : Row := fun j => (a.stage (-j).toNat).deck.x j

theorem stable (i : Nat) : Preserves a.ocean (a.stage i).deck.x (a.stage i).limit := by
  intro j h
  rcases Nat.le_total i (-j).toNat with l | l
  · exact (a.chain l).2 j h
  have e := a.advances (-j).toNat
  exact ((a.chain l).2 j (by omega)).symm

theorem records (i : Nat) :
    Record a.ocean (a.startAt i) (a.heightAt i) (a.positive i) :=
  ((a.stable (i+1)).shrink (a.horizon _)).copy (a.window i)

theorem rays (i : Nat) : (a.stage i).deck.Above (a.index i) a.ocean := by
  intro j h
  have v : cut (a.startAt i) (a.heightAt i)≤j := by rw [startAt,heightAt,a.gate];exact h
  have z := (a.calendar i).2.2.2
  unfold finish at z
  unfold cut at v
  rw [height] at v
  exact (a.stable (i+1) j (by omega)).trans ((a.step _).1.1 j h)

end Setup

end Rule30.QueueVeto.Serial
