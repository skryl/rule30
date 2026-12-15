import Rule30.ForwardLoomSpoolHistory

/-! The same stationary column detects all successful inputs.
Removing the empty cell restores the entire eleven-tick rhythm. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Queue.Flare (rings)
open Rotor.Front.Pair.Compass.Queue.Flare.Prefix (alarm hears)
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (lost intact breaks pulse)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (stops program)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (live state)

def detects (w : Word) := ∃u,lost (code.row w) u
def release (n : Nat) (w : Word) := run (code.row w) (ticks n w)

variable {n b c z : Nat} {s : Word}

theorem contact (h : Valid n b z s) (l : c≤n) :
    let w := input n b c z s
    release n w (pin n w)=true ↔ b≤c := by
  dsimp only
  rw [release,(h.past l).actual,h.expand l]
  exact Fold.chosen n h.previous l

theorem ringsAt (h : Valid n b z s) (l : c≤n) :
    rings (code.row (input n b c z s)) ↔ b≤c :=
  (h.past l).window.signal.trans (contact h l)

theorem beat (h : Valid n b z s) (l : c≤n) (u : Nat) :
    let w := input n b c z s
    breaks (code.row w) u ↔ u=report n w ∧ b≤c := by
  dsimp only
  rw [(h.past l).window.date]
  exact and_congr_right (fun _ => contact h l)

theorem word (h : Valid n b z s) (l : c≤n) (u : Nat) :
    let w := input n b c z s
    Rotor.Front.Pair.Compass.Queue.Flare.first (code.row w) u ↔ u=report n w+1 ∧ b≤c := by
  dsimp only
  rw [(h.past l).window.exact]
  exact and_congr_right (fun _ => contact h l)

theorem listens (h : Valid n b z s) (l : c≤n) : detects (input n b c z s) ↔ b≤c :=
  (h.past l).window.event.trans (contact h l)

theorem correct (h : Valid n b z s) (l : Fold.legal n b c) :
    detects (input n b c z s) ↔ stops (input n b c z s) :=
  (listens h (h.bound l)).trans (classification h l).symm

theorem spatial (h : Valid n b z s) (l : Fold.legal n b c) :
    alarm.eventually (code.row (input n b c z s)) ↔ stops (input n b c z s) :=
  (hears _).trans ((ringsAt h (h.bound l)).trans (classification h l).symm)

theorem periodic (h : Valid n b z s) (a : c<b) :
    let x := code.row (input n b c z s)
    intact x ∧ (∀u,run x u 2=pulse u) ∧
      ∀p,0<p → (∀u,run x (u+p) 2=run x u 2) → 11≤p := by
  have l : c≤n := by have := h.le;omega
  exact (h.past l).window.stable (Bool.eq_false_iff.mpr
    (fun e => Nat.not_le_of_gt a ((contact h l).mp e)))

theorem broken (h : Valid n b z s) (l : c≤n) (a : b≤c) :
    let w := input n b c z s
    breaks (code.row w) (report n w) :=
  (beat h l _).mpr ⟨rfl,a⟩

theorem rhythm (h : Valid n b z s) (l : c≤n) (u : Nat) (g : u<report n (input n b c z s)) :
    run (code.row (input n b c z s)) u 2=pulse u :=
  (h.past l).window.prior g

theorem veto (h : Valid n b z s) (l : c≤n) (a : b≤c) :
    let w := input n b c z s
    let y := Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip (release n w) (pin n w)
    ¬rings y ∧ ∀u,Spark.Gate.patched (code.row w) y (ticks n w) u 2=pulse u :=
  (h.past l).window.veto ((contact h l).mpr a)

theorem hardPhysical : ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular detects :=
  nonregular 0 (fun _ _ _ _ _ _ h l => listens h (h.bound l))

end Rule30.ForwardLoom.Spool
