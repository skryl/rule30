import Rule30.QueueVetoSerialFinite

/-! The whole universal five-rule source on every finite patch
and on the nonperiodic limiting row. Each patch has fixed
backgrounds and an exact local test of a selected command. -/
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
open Penta.Pulse (input source)
open Penta.Veil.Boot (seed)
open Rekey.Universal (deck)

namespace Setup

def slot (a : Setup) (n : Nat) := a.ticket (a.stage n)

theorem slots (a : Setup) (n : Nat) : n≤a.slot n := by
  have h := a.advances n
  unfold slot ticket
  omega

theorem ordered (a : Setup) {i n : Nat} (l : i≤n) : a.slot i≤a.slot n := by
  have e := (a.chain l).1
  have f := (a.order l).1
  unfold slot ticket
  rw [e.2,(e.taps 0 (Nat.zero_le _)).1]
  omega

end Setup

namespace Universal

variable (p : Two.CM.Table) (s : Two.CM.State)

def origin := Rekey.offset source deck (input p s) (seed deck (input p s))
  (Carry.Universal.chosen p s 0) 0

def firstDeck : Deck where
  x := Carry.Universal.panel p s 0 0
  z := origin p s
  c := Carry.Universal.clockAt p s 0 0
  localEq := rfl
  pace := Rekey.Universal.size

def setup : Setup where
  p := source
  w := input p s
  b := firstDeck p s
  L := (-origin p s).toNat+Carry.Universal.due p s 0 0+
    Chorus.lag+TagRelay.Apex.Beacon.Long.length count
  goal := Penta.Pulse.tick
  grows := Penta.Pulse.tick_bound
  live := Penta.Pulse.live p s
  ready := ⟨Carry.Universal.prepared p s 0 0,Carry.Universal.startup p s 0 0⟩

theorem backgrounds (n : Nat) :
    Base ((setup p s).patch n) 13 51 ∧
    Rightmost ((setup p s).patch n) (fun _ => false) (2+origin p s+(setup p s).translated n) := by
  refine ⟨(setup p s).western n,(setup p s).eastern n ?_ ?_⟩
  · exact Carry.endpoint source (input p s) (Carry.Universal.chosen p s 0) 0
  change -884-↑((-origin p s).toNat+Carry.Universal.due p s 0 0+
    Chorus.lag+TagRelay.Apex.Beacon.Long.length count)≤2+origin p s
  omega

theorem accurate (c : Fast.Clock) (h : Carry.Reader.Loaded c (input p s))
    (g : Carry.Reader.Flags c (input p s).length) :
    Carry.Reader.detects c ↔ Two.CM.Terminates p s := by
  rw [Carry.Reader.detects,←Penta.Pulse.terminates]
  constructor
  · rintro ⟨i,v⟩
    by_cases a : i<(input p s).length
    · rw [Carry.Reader.initial source c _ g _ a] at v
      exact Bool.noConfusion v
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
    obtain ⟨⟨j,rfl⟩,u⟩ := (Carry.Reader.timed source c _ h g k (Penta.Pulse.live p s k)).mp v
    exact ⟨j,u⟩
  rintro ⟨j,u⟩
  exact ⟨_,(Carry.Reader.timed source c _ h g _ (Penta.Pulse.live p s _)).mpr ⟨⟨j,rfl⟩,u⟩⟩

theorem complete (n : Nat) :
    Carry.Reader.detects ((setup p s).finalDeck n).c ↔ Two.CM.Terminates p s :=
  accurate p s _ ((setup p s).atEnd n).1 ((setup p s).atEnd n).2

theorem limiting :
    Carry.Reader.detects (setup p s).full.c ↔ Two.CM.Terminates p s :=
  accurate p s _ (setup p s).loaded.1 (setup p s).loaded.2

theorem sound (n : Nat) (h : (setup p s).positive n) : Two.CM.Terminates p s :=
  (Penta.Pulse.terminates p s).mp ⟨(setup p s).slot n,h⟩

theorem steady (h : Two.CM.Terminates p s) :
    ∃n,∀i≥n,(setup p s).positive i := by
  obtain ⟨n,r⟩ := (Penta.Pulse.permanent p s).mpr h
  exact ⟨n,fun i l => r _ (Nat.le_trans l ((setup p s).slots i))⟩

end Universal

end Rule30.QueueVeto.Serial
