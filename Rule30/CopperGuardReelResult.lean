import Rule30.CopperGuardReelListener
import Rule30.CopperGuardReelRead
/-! An all-time single-column detector for the scheduled Fuse family.
The sender gives the first two generated bits separate physical tests.
The seven-state listener has no access to either schedule or the size n. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Ruler (frame)
open Queue.Fast (Clock Top)
open DoubleTape (Returns)
open Fuse (count epoch strobe current payload)
open Queue.Binary (age parse)
open Queue.Flare.Focus.Path (live)
variable (n : Nat) (a b : Bool)

namespace Socket
variable (s : Socket)

theorem armed : Armed (s.seed a b) (Queue.Flare.site 0) := by
  have y := (s.fitted a b).head
  rw [←run_add] at y
  exact GuardReed.armed s.fits (rest y)

theorem first :
    Column.initialPair (s.seed a b) (Stop.arrival s.date a b-1) := by
  have y := (s.signal a b _).mpr rfl
  have u := y.1.1
  rw [←Column.Heartbeat.pair_time (s.armed a b),Nat.sub_add_cancel (by omega)]
  exact y

theorem pulse (i : Nat) :
    Listener.hit (s.seed a b) i ↔ i+1=Stop.arrival s.date a b ∧ (a && b)=false := by
  have u := ((s.signal a b _).mpr rfl).1.1
  rw [Listener.pulse (s.first a b),Nat.sub_add_cancel (by omega),Stop.phase s.residue]
  exact and_congr (by omega) Iff.rfl

theorem detected : Listener.alarm (s.seed a b) ↔ (a && b)=false := by
  have u := ((s.signal a b _).mpr rfl).1.1
  rw [Listener.detects (s.first a b),Nat.sub_add_cancel (by omega),Stop.phase s.residue]

end Socket

theorem proper (i : Nat) :
    Listener.hit (seed n a b) i ↔
      i+1=Stop.arrival (layout n).date a b ∧ Duo.active a b :=
  (layout n).pulse a b i

theorem correct :
    let s := CTS.initial Flag.program (Fuse.input n a b)
    (Listener.alarm (seed n a b) ↔ Halts CTS.next CTS.halted s) ∧
    (Listener.alarm (seed n a b) ↔ Halts CTS.next Flag.detected s) := by
  obtain ⟨u,v⟩ := Fuse.outcome n a b
  have q : Listener.alarm (seed n a b) ↔ Duo.active a b := (layout n).detected a b
  exact ⟨q.trans u.symm,q.trans v.symm⟩

theorem silent (i : Nat) : ¬Listener.hit (seed n true true) i := by
  rw [proper];simp [Duo.active]

theorem sameUpper (i : Int) (l : (layout n).upper-↑(tick n)<i) :
    seed n a b i=seed n true true i := by
  apply Edge.previous ((layout n).finite a b) ((layout n).finite true true)
    (t:=tick n) (a:=(layout n).upper-↑(tick n)+1) _ i (by omega)
  intro j g
  have v : 0<j+↑(layout n).time-(layout n).upper := by unfold tick at g;omega
  rw [frame,frame,tick,Socket.installed,Socket.installed,Socket.board,Socket.board,
    Beam.east,Beam.east,Socket.top _ _ _ _ (by omega),Socket.top _ _ _ _ (by omega),
    Dart.lane,Dart.lane,if_pos v,if_pos v]

end Rule30.Copper.GuardReel
