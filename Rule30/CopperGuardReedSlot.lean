import Rule30.CopperGuardReedDock

/-! The receiver at a Chorus appointment. The first test can be
observed at the same public tick on every input. Unlike the Pin,
a low reopens the station for later physical tests. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open Penta

def place (H T : Nat) : Int := 49+143*(↑H+1)-↑(T/2)
def deadline (H : Nat) := 94+286*(H+1)
def shift (H T : Nat) (i : Int) := place H T-i
def mount (H : Nat) (x : Row) (T : Nat) (i : Int) :=
  install (Beam.east x (shift H T i)) T (place H T)

variable {H T : Nat} (x : Row) (i : Int)

theorem fits (h : Chorus.Slot H T) : Fits T (place H T) := by
  obtain ⟨_,_⟩ := h
  unfold Fits place;omega

theorem aligned (h : Chorus.Slot H T) : due T (place H T)=deadline H := by
  obtain ⟨_,_⟩ := h
  unfold due deadline place;omega

theorem cover : Head (run (mount H x T i) T) (place H T) := connected ..

theorem history (u : Nat) (j : Int) (r : i-↑T≤j-↑u) :
    run (mount H x T i) u (j+shift H T i)=run x u j := by
  rw [mount,preserve _ _ _ _ _ (by unfold shift;omega),Beam.translate,Int.add_sub_cancel]

theorem sent : run (mount H x T i) T (place H T)=run x T i := by
  have e := history (H:=H) (T:=T) x i T i (Int.le_refl _)
  rwa [show i+shift H T i=place H T by unfold shift;omega] at e

theorem firstTest (h : Chorus.Slot H T) :
    Column.Heartbeat.breaks (mount H x T i) (deadline H) ↔ run x T i=true := by
  rw [←aligned h,positive (fits h) (cover ..),sent]

theorem readyAgain (e : run x T i=false) :
    Rest (run (mount H x T i) (T+11)) (place H T-7) := by
  rw [run_add]
  exact rejectHead (cover ..) ((sent ..).trans e)

theorem recurring (h : Chorus.Slot H T) :
    Column.detects (mount H x T i) ↔
      ∃j, input (run (mount H x T i) (T+11*j)) (place H T-7)=8 := by
  rw [detects (fits h) (rest (cover ..))]
  apply exists_congr
  intro j
  rw [run_add]
  rfl

end Rule30.Copper.GuardReed
