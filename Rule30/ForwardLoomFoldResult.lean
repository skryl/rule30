import Rule30.ForwardLoomFoldCode

/-! The one-column detector compares the two populations across
the entire rectangle. Source equivalence uses the promised regions. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Queue.Flare (rings)
open Rotor.Front.Pair.Compass.Queue.Flare.Prefix (alarm hears)
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (lost intact breaks pulse)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (stops)
open Cadence (Flags Window)

def detects (w : Word) := ∃u,lost (code.row w) u
def release (n : Nat) (w : Word) := run (code.row w) (ticks n w)

variable (n : Nat) {b c : Nat} {s : Flags}

theorem contact (h : Valid n b s) (l : c≤n) :
    let w := input n b c s
    release n w (pin n w)=true ↔ b≤c := by
  dsimp only
  rw [release,installed n (h.positive n) (lengthIn n h l),actual n _ (lengthIn n h l)
    (h.positive n),chosen n h l]

theorem armed (h : Valid n b s) (l : c≤n) :
    let w := input n b c s
    Window (code.row w) (ticks n w) (address n w) :=
  window n (h.positive n) (lengthIn n h l)

theorem ringsAt (h : Valid n b s) (l : c≤n) :
    rings (code.row (input n b c s)) ↔ b≤c :=
  (armed n h l).signal.trans (contact n h l)

theorem date (h : Valid n b s) (l : c≤n) (u : Nat) :
    let w := input n b c s
    breaks (code.row w) u ↔ u=report n w ∧ b≤c := by
  dsimp only
  rw [(armed n h l).date]
  exact and_congr_right (fun _ => contact n h l)

theorem word (h : Valid n b s) (l : c≤n) (u : Nat) :
    let w := input n b c s
    Rotor.Front.Pair.Compass.Queue.Flare.first (code.row w) u ↔
      u=report n w+1 ∧ b≤c := by
  dsimp only
  rw [(armed n h l).exact]
  exact and_congr_right (fun _ => contact n h l)

theorem listens (h : Valid n b s) (l : c≤n) : detects (input n b c s) ↔ b≤c :=
  (armed n h l).event.trans (contact n h l)

theorem correct (h : Valid n b s) (l : legal n b c) :
    detects (input n b c s) ↔ stops (input n b c s) :=
  (listens n h (l.bound n h)).trans (classification n h l).symm

theorem spatial (h : Valid n b s) (l : legal n b c) :
    alarm.eventually (code.row (input n b c s)) ↔ stops (input n b c s) :=
  (hears _).trans ((ringsAt n h (l.bound n h)).trans (classification n h l).symm)

theorem periodic (h : Valid n b s) (a : c<b) :
    let x := code.row (input n b c s)
    intact x ∧ (∀u,run x u 2=pulse u) ∧
      ∀p,0<p → (∀u,run x (u+p) 2=run x u 2) → 11≤p := by
  have l : c≤n := by have := h.le;omega
  exact (armed n h l).stable (Bool.eq_false_iff.mpr
    (fun e => Nat.not_le_of_gt a ((contact n h l).mp e)))

theorem broken (h : Valid n b s) (l : c≤n) (a : b≤c) :
    let w := input n b c s
    breaks (code.row w) (report n w) :=
  (date n h l _).mpr ⟨rfl,a⟩

theorem rhythm (h : Valid n b s) (l : c≤n) (u : Nat) (g : u<report n (input n b c s)) :
    run (code.row (input n b c s)) u 2=pulse u :=
  (armed n h l).prior g

theorem veto (h : Valid n b s) (l : c≤n) (a : b≤c) :
    let w := input n b c s
    let y := Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip (release n w) (pin n w)
    ¬rings y ∧ ∀u,Spark.Gate.patched (code.row w) y (ticks n w) u 2=pulse u :=
  (armed n h l).veto ((contact n h l).mpr a)

theorem hardPhysical : ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular detects :=
  nonregular 0 (fun n _ _ _ _ h l => listens n h (l.bound n h))

end Rule30.ForwardLoom.Fold
