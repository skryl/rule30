import Rule30.QueueVetoSerialUniversal

/-! A test with no clock at the terminal. The family covers
arbitrarily many certified reports per installation. The last
selected report is still chosen during preparation. -/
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

namespace Universal

theorem continues {Q : Type} [DecidableEq Q] {p : Penta.Counter.Program Q}
    (d : Penta.Twin.Timing p) (wide : 20*d.F≤d.A) (s : Two.Config Q) {i j : Nat}
    (h : Penta.Twin.receive d (Penta.Twin.install d s) i=some true) (l : i≤j) :
    Penta.Twin.receive d (Penta.Twin.install d s) j=some true := by
  obtain ⟨a,b⟩ := (Penta.Twin.detected d wide s (Penta.Twin.fits s.x s.y) i).mp h
  exact (Penta.Twin.detected d wide s (Penta.Twin.fits s.x s.y) j).mpr
    ⟨Nat.le_trans a l,Penta.Twin.stopped_later b (Nat.sub_le_sub_right l _)⟩

variable (p : Two.CM.Table) (s : Two.CM.State)

theorem retained {i n : Nat} (l : i≤n) (v : (setup p s).positive i) : (setup p s).positive n :=
  continues Penta.Pulse.timing Penta.Pulse.wide
    (DoubleRelay.Bobbin.Universal.initial (Two.CM.program p) (Two.CM.start p s))
    v ((setup p s).ordered l)

/-- Logical fidelity. The final contact itself is a further
real read. This implication does not assert a physical wire from
the earlier stationary latch into the terminal. -/
theorem anyEarlier (n : Nat) :
    Column.detects ((setup p s).patch n) ↔ ∃i,i≤n ∧ (setup p s).positive i := by
  rw [(setup p s).signal]
  exact ⟨fun u => ⟨n,Nat.le_refl _,u⟩,fun ⟨_,l,v⟩ => retained p s l v⟩

theorem prior {n i : Nat} (l : i<n) (dense : Bool) (t : Nat)
    (z : t≤deadline ((setup p s).heightAt i)-11)
    (v : Chorus.matchAt (run ((setup p s).finalDeck n).x ((setup p s).startAt i)) dense t) :
    Column.detects ((setup p s).patch n) :=
  ((setup p s).signal n).mpr (retained p s (Nat.le_of_lt l)
    ((((setup p s).historical n l).fixed.testAt dense t z).mp v).1)

theorem forever (n : Nat) (h : ¬Two.CM.Terminates p s) (t : Nat) :
    ¬Column.pair ((setup p s).patch n) t :=
  fun v => h (sound p s n (((setup p s).signal n).mp ⟨t,v⟩))

theorem localTest (n : Nat) (h : Column.detects ((setup p s).patch n)) :
    Carry.Reader.detects ((setup p s).finalDeck n).c :=
  (complete p s n).mpr (sound p s n (((setup p s).signal n).mp h))

theorem terminal (cut : Nat) :
    (∃n,cut≤n ∧ Column.detects ((setup p s).patch n)) ↔ Two.CM.Terminates p s := by
  constructor
  · rintro ⟨n,_,u⟩
    exact (complete p s n).mp (localTest p s n u)
  intro u
  obtain ⟨n,f⟩ := steady p s u
  exact ⟨max n cut,Nat.le_max_right ..,((setup p s).signal _).mpr (f _ (Nat.le_max_left ..))⟩

theorem serial (cut : Nat) (dense : Bool) :
    (∃n,cut≤n ∧ Chorus.matchAt (run (setup p s).ocean ((setup p s).startAt n))
      dense (deadline ((setup p s).heightAt n)-11)) ↔ Two.CM.Terminates p s := by
  constructor
  · rintro ⟨n,_,u⟩
    exact sound p s n ((((setup p s).records n).testAt _ _ (Nat.le_refl _)).mp u).1
  intro u
  obtain ⟨n,l,v⟩ := (terminal p s cut).mpr u
  exact ⟨n,l,(((setup p s).records n).testAt _ _ (Nat.le_refl _)).mpr
    ⟨((setup p s).signal n).mp v,rfl⟩⟩

end Universal

end Rule30.QueueVeto.Serial
