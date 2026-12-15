import Rule30.ForwardLoomPivotCode

/-! For each admitted input the first missed beat agrees with
actual empty tape. Which prefix writes happen when changes the
contact tick, contact site and break date at a fixed length. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare (rings)
open Rotor.Front.Pair.Compass.Queue.Flare.Prefix (alarm hears)
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (lost intact breaks pulse)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (stops)
open Cadence (Window)

def detects (w : Word) := ∃u,lost (code.row w) u
def release (n i j : Nat) (s : Bits) := run (code.row (input n i j s)) (ticks n i (pre s))

variable (n : Nat) {i j : Nat} {s : Bits}

theorem window (h : valid n i s) (l : i≤n) (b : j≤i) :
    Window (code.row (input n i j s)) (ticks n i (pre s)) (address n i (pre s)) := by
  rw [installed n h l (Nat.le_trans b l)]
  exact opening n i _ _ (width n h) l

theorem bit (h : valid n i s) (l : i≤n) (b : j≤i) :
    release n i j s (pin n i (pre s))=true ↔ j=i := by
  rw [release,installed n h l (Nat.le_trans b l),actual n i _ _ (width n h) l,chosen n l b]

theorem ringsAt (h : valid n i s) (l : i≤n) (b : j≤i) : rings (code.row (input n i j s)) ↔ j=i :=
  (window n h l b).signal.trans (bit n h l b)

theorem date (h : valid n i s) (l : i≤n) (b : j≤i) (u : Nat) :
    breaks (code.row (input n i j s)) u ↔ u=report n i (pre s) ∧ j=i := by
  rw [(window n h l b).date]
  exact and_congr_right (fun _ => bit n h l b)

theorem word (h : valid n i s) (l : i≤n) (b : j≤i) (u : Nat) :
    Rotor.Front.Pair.Compass.Queue.Flare.first (code.row (input n i j s)) u ↔
      u=report n i (pre s)+1 ∧ j=i := by
  rw [(window n h l b).exact]
  exact and_congr_right (fun _ => bit n h l b)

theorem listens (h : valid n i s) (l : i≤n) (b : j≤i) : detects (input n i j s) ↔ j=i :=
  (window n h l b).event.trans (bit n h l b)

theorem correct (h : valid n i s) (l : i≤n) (b : j≤i) : detects (input n i j s) ↔ stops (input n i j s) :=
  (listens n h l b).trans (classification n h l b).symm

theorem spatial (h : valid n i s) (l : i≤n) (b : j≤i) : alarm.eventually (code.row (input n i j s)) ↔
    stops (input n i j s) := (hears _).trans ((ringsAt n h l b).trans (classification n h l b).symm)

theorem periodic (h : valid n i s) (l : i≤n) (b : j<i) :
    let x := code.row (input n i j s)
    intact x ∧ (∀u,run x u 2=pulse u) ∧
      ∀p,0<p → (∀u,run x (u+p) 2=run x u 2) → 11≤p :=
  (window n h l (Nat.le_of_lt b)).stable (Bool.eq_false_iff.mpr
    (fun e => Nat.ne_of_lt b ((bit n h l (Nat.le_of_lt b)).mp e)))

theorem broken (h : valid n i s) (l : i≤n) : breaks (code.row (full n i s)) (report n i (pre s)) :=
  (date n h l (Nat.le_refl _) _).mpr ⟨rfl,rfl⟩

theorem rhythm (h : valid n i s) (l : i≤n) (b : j≤i) (u : Nat) (g : u<report n i (pre s)) :
    run (code.row (input n i j s)) u 2=pulse u :=
  (window n h l b).prior g

theorem veto (h : valid n i s) (l : i≤n) :
    let y := Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip
      (release n i i s) (pin n i (pre s))
    ¬rings y ∧ ∀u,Spark.Gate.patched (code.row (full n i s)) y (ticks n i (pre s)) u 2=pulse u :=
  (window n h l (Nat.le_refl _)).veto ((bit n h l (Nat.le_refl _)).mpr rfl)

theorem hardPhysical : ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular detects :=
  nonregular 0 (fun n _ i l _ b => listens n (canonical n i) l b)

end Rule30.ForwardLoom.Pivot
