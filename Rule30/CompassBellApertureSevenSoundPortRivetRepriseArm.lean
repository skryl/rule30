import Rule30.CompassBellApertureSevenSoundPortRivetRepriseCycle
import Rule30.CompassBellApertureSevenSoundPortRivetReefEdit

/-! The stationary receiver itself checks a live pair every thirteen
ticks. A missed local probe restores its admission condition. A
single-site diagnostic at either operand of any such probe would
cause an immediate break. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open Compass.Pulse (Word)

structure Miss (x : Row) : Prop where
  ready : Reef.Ready x
  check : Reef.contact x=true
  low : Reef.read x=false
  renew : Reef.Fresh (run x 13)
  sensitive : ∀i : Int,i=2 ∨ i=4 → Reef.Loss (Sentry.flip x i) 0

theorem miss {x : Row} (a : Reef.Ready x) (g : Reef.read x=false) : Miss x :=
  ⟨a,a.marked,g,(a.next g).2,fun _ u=>(Reef.quietEdit a g u).2.1⟩

variable (w : Word) (k n : Nat)

def lap := Pin.laps (date w k n) n

theorem setup (b : Bool) : Pin.Prepared (board w k n b) (date w k n) n :=
  (slot w k n).ready _

theorem trigger : Reef.Trigger (board w k n true) (lap w k n) :=
  (setup w k n true).fresh.toReady.receives.mp
    ((setup w k n true).arrival (signal w k n true)).1

theorem waiting (b : Bool) (i : Nat) (h : b=true → i<lap w k n) :
    Miss (run (board w k n b) (13*i)) := by
  have f := setup w k n b
  have a : Reef.Held (board w k n b) (i+1) := by
    cases b
    · exact fun m _=>(f.off (signal w k n false)).1 m
    exact fun m u=>(trigger w k n).1 m (by have := h rfl;omega)
  exact miss (f.fresh.toReady.renew (j:=i) (fun m u=>a m (by omega))).2 (a i (by omega))

theorem accepts :
    let x := Reef.row (board w k n true) (lap w k n)
    Reef.Fresh x ∧ Reef.contact x=true ∧ Reef.read x=true ∧ Reef.Report (run x 4) true := by
  have d := (setup w k n true).fresh
  have e := trigger w k n
  have a : Reef.Fresh (Reef.row (board w k n true) (lap w k n)) := by
    cases j : lap w k n with
    | zero => exact d
    | succ i => exact d.toReady.fresh (j ▸ e.1)
  refine ⟨a,a.toReady.marked,e.2,?_⟩
  have g := a.toReady.report
  rw [e.2] at g
  exact g

theorem aligns (m : Nat) (l : m≤k) :
    tick w k n true (copyAt w m)≤date w k n := by
  rw [←contact]
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · exact Nat.le_of_lt (earlier w k n true (by unfold copyAt stage;omega))
  exact Nat.le_refl _

theorem recur (j : Nat) (l : j+13≤k) :
    ∃m,j≤m ∧ m<j+13 ∧ parses w k n true (copyAt w m) (true::rest m) ∧
      tick w k n true (copyAt w m)<date w k n ∧
      Miss (run (board w k n true) (tick w k n true (copyAt w m))) := by
  obtain ⟨m,a,g,p⟩ := full w k n j 0
  have less : tick w k n true (copyAt w m)<date w k n := by
    rw [←contact]
    exact earlier w k n true (by unfold copyAt stage;omega)
  refine ⟨m,a,g,repeated w k n m,less,?_⟩
  obtain ⟨r,e⟩ : ∃r,tick w k n true (copyAt w m)=13*r :=
    ⟨tick w k n true (copyAt w m)/13,by omega⟩
  rw [e]
  exact waiting w k n true r (by unfold lap Pin.laps Pin.epoch;omega)

end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
