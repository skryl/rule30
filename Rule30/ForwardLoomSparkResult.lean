import Rule30.ForwardLoomSparkCode

/-! A stationary oscillator for actual empty tape. Both the
one-column loss and the one-row word are tested at all ticks. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Queue.Flare (rings)
open Rotor.Front.Pair.Compass.Queue.Flare.Prefix (alarm)
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (lost intact breaks pulse)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Rotor.Front.Pair.Compass.Pulse (Word)

def detects (w : Word) := ∃u,lost (code.row w) u
def stops (w : Word) := Halts CTS.next CTS.halted (CTS.initial program w)
def report (n : Nat) := miss (ticks n)
def key (n : Nat) := probe (ticks n)
def release (n : Nat) (w : Word) := run (code.row w) (ticks n)

variable (n : Nat) {j : Nat}

theorem pin (l : j≤n+1) :
    release n (input n j) (key n)=true ↔ j=n+1 := by
  rw [release,key,actual n _ (width n l),chosen n l]

theorem ringsAt (l : j≤n+1) : rings (code.row (input n j)) ↔ j=n+1 :=
  (opening n _ (width n l)).signal.trans (pin n l)

theorem date (l : j≤n+1) (u : Nat) :
    breaks (code.row (input n j)) u ↔ u=report n ∧ j=n+1 := by
  rw [(opening n _ (width n l)).date]
  exact and_congr_right (fun _ => pin n l)

theorem word (l : j≤n+1) (u : Nat) :
    Rotor.Front.Pair.Compass.Queue.Flare.first (code.row (input n j)) u ↔
      u=report n+1 ∧ j=n+1 := by
  rw [(opening n _ (width n l)).exact]
  exact and_congr_right (fun _ => pin n l)

theorem listens (l : j≤n+1) : detects (input n j) ↔ j=n+1 :=
  (opening n _ (width n l)).event.trans (pin n l)

theorem correct (l : j≤n+1) : detects (input n j) ↔ stops (input n j) :=
  (listens n l).trans (classification n l).symm

theorem spatial (l : j≤n+1) : alarm.eventually (code.row (input n j)) ↔ stops (input n j) :=
  (Rotor.Front.Pair.Compass.Queue.Flare.Prefix.hears _).trans
    ((ringsAt n l).trans (classification n l).symm)

theorem periodic (l : j<n+1) :
    let x := code.row (input n j)
    intact x ∧ (∀u,run x u 2=pulse u) ∧
      ∀p,0<p → (∀u,run x (u+p) 2=run x u 2) → 11≤p :=
  (opening n _ (width n (Nat.le_of_lt l))).stable
    ((actual n _ (width n (Nat.le_of_lt l))).trans (off n l))

theorem broken : breaks (code.row (full n)) (report n) :=
  (date n (Nat.le_refl _) _).mpr ⟨rfl,rfl⟩

theorem rhythm (l : j≤n+1) (u : Nat) (h : u<report n) :
    run (code.row (input n j)) u 2=pulse u :=
  (opening n _ (width n l)).prior h

theorem alarmBit (l : j≤n+1) :
    pulse (report n)=true ∧
    run (code.row (input n j)) (report n) 2=(!(release n (input n j) (key n))) :=
  (opening n _ (width n l)).lostBeat

theorem hard : ¬regular detects := nonregular _ (by decide : 0<1) (fun k _ _ => listens k)

end Rule30.ForwardLoom.Spark.Source
