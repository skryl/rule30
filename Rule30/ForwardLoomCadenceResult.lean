import Rule30.ForwardLoomCadenceCode

/-! For each admitted input the first missed beat agrees with
actual empty tape. Which prefix writes happen when changes the
contact tick, contact site and break date at a fixed length. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare (rings)
open Rotor.Front.Pair.Compass.Queue.Flare.Prefix (alarm hears)
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (lost intact breaks pulse)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (stops)

def detects (w : Word) := ∃u,lost (code.row w) u
def release (n j : Nat) (s : Flags) := run (code.row (input n j s)) (ticks n (pad s))

variable (n : Nat) {j : Nat} {s : Flags}

theorem encoded (h : valid n s) (l : j≤n+1) :
    code.row (input n j s)=board n (pad s) (tail n j) :=
  installed n (width h) (lengthIn n h l)

theorem window (h : valid n s) (l : j≤n+1) :
    Window (code.row (input n j s)) (ticks n (pad s)) (address n (pad s)) := by
  rw [encoded n h l]
  exact opening n _ _ (width h)

theorem bit (h : valid n s) (l : j≤n+1) :
    release n j s (pin n (pad s))=true ↔ j=n+1 := by
  rw [release,encoded n h l,actual n _ _ (width h),chosen n l]

theorem ringsAt (h : valid n s) (l : j≤n+1) : rings (code.row (input n j s)) ↔ j=n+1 :=
  (window n h l).signal.trans (bit n h l)

theorem date (h : valid n s) (l : j≤n+1) (u : Nat) :
    breaks (code.row (input n j s)) u ↔ u=report n (pad s) ∧ j=n+1 := by
  rw [(window n h l).date]
  exact and_congr_right (fun _ => bit n h l)

theorem word (h : valid n s) (l : j≤n+1) (u : Nat) :
    Rotor.Front.Pair.Compass.Queue.Flare.first (code.row (input n j s)) u ↔
      u=report n (pad s)+1 ∧ j=n+1 := by
  rw [(window n h l).exact]
  exact and_congr_right (fun _ => bit n h l)

theorem listens (h : valid n s) (l : j≤n+1) : detects (input n j s) ↔ j=n+1 :=
  (window n h l).event.trans (bit n h l)

theorem correct (h : valid n s) (l : j≤n+1) : detects (input n j s) ↔ stops (input n j s) :=
  (listens n h l).trans (classification n h l).symm

theorem spatial (h : valid n s) (l : j≤n+1) : alarm.eventually (code.row (input n j s)) ↔
    stops (input n j s) := (hears _).trans ((ringsAt n h l).trans (classification n h l).symm)

theorem periodic (h : valid n s) (l : j<n+1) :
    let x := code.row (input n j s)
    intact x ∧ (∀u,run x u 2=pulse u) ∧
      ∀p,0<p → (∀u,run x (u+p) 2=run x u 2) → 11≤p :=
  (window n h (Nat.le_of_lt l)).stable (Bool.eq_false_iff.mpr
    (fun e => Nat.ne_of_lt l ((bit n h (Nat.le_of_lt l)).mp e)))

theorem broken (h : valid n s) : breaks (code.row (full n s)) (report n (pad s)) :=
  (date n h (Nat.le_refl _) _).mpr ⟨rfl,rfl⟩

theorem rhythm (h : valid n s) (l : j≤n+1) (u : Nat) (g : u<report n (pad s)) :
    run (code.row (input n j s)) u 2=pulse u :=
  (window n h l).prior g

theorem veto (h : valid n s) :
    let y := Rotor.Front.Pair.Compass.Queue.Flare.Copy.flip
      (release n (n+1) s) (pin n (pad s))
    ¬rings y ∧ ∀u,Spark.Gate.patched (code.row (full n s)) y (ticks n (pad s)) u 2=pulse u :=
  (window n h (Nat.le_refl _)).veto ((bit n h (Nat.le_refl _)).mpr rfl)

end Rule30.ForwardLoom.Cadence
