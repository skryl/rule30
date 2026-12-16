import Rule30.CompassBellApertureSevenSoundPortRivetLedgerRoute
import Rule30.CompassBellApertureSevenSoundPortPilotCompare

/-! Two arbitrary binary fields feed the twelve-phase Twins
program. One pass writes one unit per high datum. Each later
matching pass compares a fresh digit and halves both fields. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Pilot
open Pilot.Twins

def pad : Data := List.replicate 6 false
def unit (b : Bool) := pad++(if b then Twins.bead else pad)
def field (u : Data) := u.flatMap unit
def divider := pad++Twins.gap
def finishSlot := pad++Twins.stop
def source (u v : Data) := ((field u++divider)++field v)++finishSlot
def exhausts (u v : Data) :=
  Halts CTS.next CTS.halted (CTS.initial Twins.program (source u v))

theorem one (d : Bool) : Reads 0 (unit d) 0 (Twins.units d.toNat) := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem count (u : Data) : Reads 0 (field u) 0 (Twins.units (u.count true)) := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons d u ih =>
    have a := (one d).join ih
    rw [←Twins.unitsAdd,show d.toNat+u.count true=(d::u).count true by
      cases d <;> simp [List.count_cons] <;> omega] at a
    exact a

theorem generation (u v : Data) :
    Reads 0 (source u v) 0 (Twins.tape (u.count true) (v.count true)) := by
  have sep : Reads 0 divider 0 Twins.gap := ⟨rfl,rfl⟩
  have tip : Reads 0 finishSlot 0 Twins.stop := ⟨rfl,rfl⟩
  exact (((count u).join sep).join (count v)).join tip

theorem rounds (u v : Data) (d : Nat) :
    Twins.result (source u v) (d+1)=Twins.atDepth (u.count true) (v.count true) d := by
  induction d with
  | zero =>
    rw [Twins.successor]
    exact (generation u v).stepEq
  | succ d ih =>
    rw [Twins.successor,ih,Twins.atDepth,Twins.atDepth,Twins.advanceRun]

theorem branch (u v : Data) (d : Nat) :
    CTS.halted (Pilot.endAt Twins.program (d+3) (source u v)) ↔
      u.count true%2^d≠v.count true%2^d := by
  change (Twins.result (source u v) (d+2+1)).2=[] ↔ _
  rw [rounds,Twins.digits]

theorem halts (u v : Data) : exhausts u v ↔ u.count true≠v.count true := by
  constructor
  · rintro ⟨i,g⟩ e
    exact (branch u v i).mp (Pilot.after _ _ (i:=i) (by omega) g) (by rw [e])
  intro h
  have a : u.count true<2^(u.length+v.length) :=
    Nat.lt_of_le_of_lt (by have := List.count_le_length (l:=u) (a:=true);omega) Nat.lt_two_pow_self
  have b : v.count true<2^(u.length+v.length) :=
    Nat.lt_of_le_of_lt (by have := List.count_le_length (l:=v) (a:=true);omega) Nat.lt_two_pow_self
  refine ⟨_,(branch u v (u.length+v.length)).mpr ?_⟩
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
