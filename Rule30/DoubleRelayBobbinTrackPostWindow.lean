import Rule30.DoubleRelayBobbinTrackPostCut

/-! Between two flights the old receiver is valid through the step
immediately preceding its computed disagreement, also after either
of the original bit interventions. A fresh flight renews the receiver. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Front
open TrackChime.Courier
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (stream init)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem classified {x y : Row} {u : Nat}
    (a : ∀j<3286,run x (u+j) (-884)=run y (u+j) (-884)) :
    Fast.marker x u ↔ Fast.marker y u := by
  unfold Fast.marker TagRelay.Apex.Beacon.found
  apply forall_congr'
  intro j
  apply forall_congr'
  intro l
  rw [show TagRelay.Apex.sensor=(-884:Int) from rfl,a j l]

theorem window (n u : Nat) (l : (log h n).landing+u+3286≤cutoff h n) :
    Fast.marker (row h) ((log h n).landing+u) ↔
      Triple (Latch.initial P w) (Wheel.start h n) ∧ ∃m,u=36181+68144*m := by
  apply Iff.trans _ (persistent h n u)
  apply classified
  intro j a
  exact ((frontier h n).after _).2 _ (by omega) |>.symm

/-- A length-only lower bound on each safe operating interval.
In particular it greatly exceeds the previous record's retry quota. -/
theorem long (n : Nat) : 3*(log h (n+1)).rank<cutoff h n+921 ∧
    3*(log h n).stop+2000<cutoff h n := by
  have q := separated P.length w.length n
  dsimp only at q
  have a := budget h n
  have b := plan h (n+1)
  have c := (margins h n).2
  have d := (bounds h n).2.1
  omega

theorem observed (n u : Nat) (l : (log h n).landing+u+3286+921≤3*(log h (n+1)).rank) :
    Fast.marker (row h) ((log h n).landing+u) ↔
      Triple (Latch.initial P w) (Wheel.start h n) ∧ ∃m,u=36181+68144*m :=
  window h n u (by have a := (long h n).1;omega)

theorem interrupted (n : Nat) :
    ∀j≤1048,cutoff h n+j<(log h (n+1)).receipt ∧
      run (part h n).x (cutoff h n+j) (-884+↑j) ≠ run (row h) (cutoff h n+j) (-884+↑j) := by
  have b := (bounds h n).2.2.2
  exact fun j l=>⟨by omega,(first h n j).2⟩

theorem renewed (n : Nat) :
    ∃t, t<(log h (n+1)).receipt ∧
      run (part h n).x t 164 ≠ run (row h) t 164 ∧
      run (row h) (log h (n+1)).receipt 164=
        (run (row h) (log h (n+1)).date ((log h (n+1)).site-2) &&
         run (row h) (log h (n+1)).date (log h (n+1)).site) ∧
      ∀u,(log h (n+1)).landing+u+3286≤cutoff h (n+1) →
       (Fast.marker (row h) ((log h (n+1)).landing+u) ↔
        Triple (Latch.initial P w) (Wheel.start h (n+1)) ∧ ∃m,u=36181+68144*m) := by
  obtain ⟨l,g⟩ := interrupted h n 1048 (Nat.le_refl _)
  exact ⟨_,l,g,raw h (n+1),window h (n+1)⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Front
