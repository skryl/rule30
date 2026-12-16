import Rule30.DoubleRelayBobbinTrackHeddleFeedLogic
import Rule30.DoubleRelayBobbinTrackHeddleSwitch

/-! A generated moving command becomes a permanent stationary answer. Recurrence of the raw five-tick mark needs no chosen starting date for the observer. The initial configuration still depends on the selected rank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit inspect interior)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Memory
def plug : Plug := (32,0x198d8a2ce >>> 2)

def rings (x : Row) := ∀cut,∃t≥cut,Switch.ring x t

theorem delay (x : Row) (u : Nat) : rings x ↔ rings (run x u) := by
  have g (t : Nat) : Switch.ring (run x u) t ↔ Switch.ring x (u+t) := by
    simp only [Switch.ring,Hold.hit,sample,←run_add,Nat.add_assoc]
  constructor
  · intro a cut
    obtain ⟨t,l,h⟩ := a (u+cut)
    exact ⟨t-u,by omega,(g _).mpr (by rwa [show u+(t-u)=t by omega])⟩
  intro a cut
  obtain ⟨t,l,h⟩ := a cut
  exact ⟨u+t,by omega,(g _).mp h⟩

theorem recurrent {x : Row} (r : Ready x) (l : Packet.Has x 2 plug.1 plug.2) :
    rings x ↔ x 34=true := by
  constructor
  · intro h
    obtain ⟨t,_,g⟩ := h 0
    exact ((Switch.recurring r l t).mp g).1
  intro h cut
  exact ⟨65+11*cut,by omega,(Switch.recurring r l _).mpr ⟨h,cut,rfl⟩⟩

variable {p : CTS.Program} {w : Word} (i : Nat) (h : Reader.Live p w)
include h in
theorem stored :
    let x := row p w i plug
    (∀n≥6,run x (date p w i+11*n) 2=heads p w i) ∧
    (∀t,Switch.ring x (date p w i+t) ↔ heads p w i=true ∧ ∃n,t=65+11*n) ∧
    (rings x ↔ heads p w i=true) := by
  intro x
  let y := run x (date p w i)
  have r : Ready y := ready ..
  have f : Packet.Has y 2 plug.1 plug.2 := fun k l => (loaded p w i plug k l).symm
  have d : y 34=heads p w i := delivered i plug h
  refine ⟨fun n l => ?_,fun t => ?_,?_⟩
  · rw [run_add]
    exact (Switch.delivered r f n l).trans d
  · have g := Switch.recurring r f t
    rw [d] at g
    simpa only [y,Switch.ring,Hold.hit,sample,←run_add,Nat.add_assoc] using g
  rw [delay x (date p w i),recurrent r f,d]

open Reader.Jobs (Job service payload)
variable (a : Job)
def machine (k : Nat) := row service.source (payload a) (Pulse.index a k) plug

theorem observes (k : Nat) : rings (machine a k) ↔ Pulse.decision a k=true := by
  rw [Pulse.value]
  exact (stored (Pulse.index a k) (service.ongoing a)).2.2

theorem halt (cut : Nat) :
    (∃k≥cut,rings (machine a k)) ↔ Two.CM.Terminates a.1 a.2 := by
  simp only [observes,Pulse.halt]

theorem irreversible (g : Two.CM.Terminates a.1 a.2) :
    ∃k,∀j≥k,rings (machine a j) := by
  obtain ⟨k,h⟩ := Pulse.eventually a g
  exact ⟨k,fun j l => (observes a j).mpr (h j l)⟩

variable (b e : Bool)
theorem bridge :
    let y := Bridge.receive plug b e
    (∀n≥6,sample y (11*n)=(b ^^ e)) ∧
    (∀t,Switch.ring y t ↔ (b ^^ e)=true ∧ ∃n,t=65+11*n) ∧
    (rings y ↔ (b ^^ e)=true) := by
  intro y
  have r : Ready y := Bridge.armed ..
  have f : Packet.Has y 2 plug.1 plug.2 := Bridge.pre plug b e
  have d : y 34=(b ^^ e) := Bridge.output plug b e
  refine ⟨fun n l => (Switch.delivered r f n l).trans d,fun t => ?_,?_⟩
  · rw [Switch.recurring r f,d]
  rw [recurrent r f,d]

theorem original : rings (Bridge.board plug b) ↔ b=true := by
  have g := (bridge b false).2.2
  rw [Bridge.unchanged,Bool.xor_false] at g
  exact (delay _ 7163).trans g

theorem changed :
    rings (Quiet.Beam.veto (Bridge.board plug b) 2776 4421) ↔ b=false := by
  have g := (bridge b true).2.2
  rw [Bridge.receive,Bridge.during,if_pos rfl,Bool.xor_true,Bool.not_eq_true'] at g
  exact (delay _ 4387).trans g

end Memory

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Feed
