import Rule30.DoubleRelayBobbinTrackNineSupply
import Rule30.FlareTrackNineSignal

/-! Exact correspondence of each requested raw bit and a physical contact on one orbit, up to the first alarm. Contacts tap one travelling event. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nine
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones)
set_option Elab.async false
variable {e u w : Word} {a b : Bool} {i j k m n t d : Nat}

open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Nine (row starts aPin bPin cPin trigger pins intact detects)

def listening (x : Row) (i : Nat) :=
  ∀j, j+1<46+286*i → ¬Column.initialPair x j

def image (b : Bool) (e : Word) (m : Nat) (u : Word) :=
  row b (initialIndex e m) u

theorem positive (e : Word) (m : Nat) : 0<initialIndex e m := by unfold initialIndex;omega

theorem contacts (h : Layout w b e m) (q : starts u (ones e))
    (g : listening (image b e m u) i) :
    (aPin (image b e m u) i=true ↔ High (boundary P w) (Stride.date P w i)) ∧
    (bPin (image b e m u) i=true ↔ High (boundary P w) (Stride.date P w i+10)) ∧
    (cPin (image b e m u) i=true ↔ High (boundary P w) (Stride.date P w i+20)) := by
  have z : b=true ∨ i≤initialIndex e m+ones e := by
    cases b
    · right
      by_cases t : i≤initialIndex e m+ones e
      · exact t
      exact False.elim (g _ (by omega) (trigger (d:=initialIndex e m) q).1)
    exact .inl rfl
  obtain ⟨a,f,c⟩ := pins q (positive e m) z
  have v := raw (i:=i) (d:=0) h (.inl rfl)
  rw [Nat.add_zero] at v
  unfold image
  rw [a,f,c,v,raw h (.inr (.inl rfl)),raw h (.inr (.inr rfl))]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem realize (h : Layout w b e m) (q : starts u (ones e)) :
    Column.detects (image b e m u) ↔ Halts CTS.next CTS.halted (boundary P w) :=
  (detects q (positive _ _)).trans (decision h).symm

theorem firing (h : Layout w false e m) (q : starts u (ones e)) :
    Ends (boundary P w) (firstEmpty e m) ∧
    Column.initialPair (image false e m u) (302+286*index e m) ∧
    Column.Heartbeat.breaks (image false e m u) (303+286*index e m) :=
  ⟨ends h,trigger q⟩

theorem shielded (h : Layout w true e m) (u : Word) :
    (¬Halts CTS.next CTS.halted (boundary P w)) ∧
    Column.Heartbeat.intact (image true e m u) :=
  ⟨live h,intact (positive _ _) _⟩

end Rule30.DoubleRelay.Bobbin.Track.Nine
