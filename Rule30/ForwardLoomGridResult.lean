import Rule30.ForwardLoomGridCode

/-! One stationary oscillator on the complete grid. Its first
miss is followed exactly one tick later by the word 0011. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare (rings)
open Rotor.Front.Pair.Compass.Queue.Flare.Prefix (alarm)
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (lost intact breaks pulse)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (probe miss)
open Spark.Source (stops)

def detects (w : Word) := ∃u,lost (code.row w) u
def report (n i : Nat) := miss (ticks n i)
def key (n i : Nat) := probe (ticks n i)
def release (n i j : Nat) := run (code.row (input n i j)) (ticks n i)

variable (n : Nat) {i j : Nat}

theorem contact (h : i≤n) (l : j≤n) : release n i j (key n i)=value n i j := by
  rw [release,key,installed n h l,actual n i l]

theorem pin (h : i≤n) (l : j≤n) : release n i j (key n i)=true ↔ j=i := by
  rw [contact n h l,chosen n h l]

theorem ringsAt (h : i≤n) (l : j≤n) : rings (code.row (input n i j)) ↔ j=i :=
  (opening n h l).signal.trans (pin n h l)

theorem beat (h : i≤n) (l : j≤n) (u : Nat) :
    breaks (code.row (input n i j)) u ↔ u=report n i ∧ j=i := by
  rw [(opening n h l).date]
  exact and_congr_right (fun _ => pin n h l)

theorem word (h : i≤n) (l : j≤n) (u : Nat) :
    Rotor.Front.Pair.Compass.Queue.Flare.first (code.row (input n i j)) u ↔
      u=report n i+1 ∧ j=i := by
  rw [(opening n h l).exact]
  exact and_congr_right (fun _ => pin n h l)

theorem listens (h : i≤n) (l : j≤n) : detects (input n i j) ↔ j=i :=
  (opening n h l).event.trans (pin n h l)

theorem correct (h : i≤n) (l : j≤n) : detects (input n i j) ↔ stops (input n i j) :=
  (listens n h l).trans (classification n h l).symm

theorem spatial (h : i≤n) (l : j≤n) :
    alarm.eventually (code.row (input n i j)) ↔ stops (input n i j) :=
  (Rotor.Front.Pair.Compass.Queue.Flare.Prefix.hears _).trans
    ((ringsAt n h l).trans (classification n h l).symm)

theorem periodic (h : i≤n) (l : j≤n) (a : j≠i) :
    let x := code.row (input n i j)
    intact x ∧ (∀u,run x u 2=pulse u) ∧
      ∀p,0<p → (∀u,run x (u+p) 2=run x u 2) → 11≤p :=
  (opening n h l).stable ((contact n h l).trans (low n h l a))

theorem broken (h : i≤n) : breaks (code.row (matched n i)) (report n i) :=
  (beat n h h _).mpr ⟨rfl,rfl⟩

theorem rhythm (h : i≤n) (l : j≤n) (u : Nat) (b : u<report n i) :
    run (code.row (input n i j)) u 2=pulse u :=
  (opening n h l).prior b

theorem alarmBit (h : i≤n) (l : j≤n) :
    pulse (report n i)=true ∧
    run (code.row (input n i j)) (report n i) 2=(!(release n i j (key n i))) :=
  (opening n h l).lostBeat

theorem hardAlarm : ¬regular detects :=
  nonregular 0 (fun n _ _ h _ l => listens n h l)

theorem veto (h : i≤n) :
    let x := code.row (matched n i)
    let y := Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip (release n i i) (key n i)
    ¬rings y ∧ ∀u,Spark.Gate.patched x y (ticks n i) u 2=pulse u :=
  (opening n h h).veto ((pin n h h).mpr rfl)

end Rule30.ForwardLoom.Grid
