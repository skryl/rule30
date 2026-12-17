import Rule30.TrackPairReadSingleReplay

/-! Every strobe, including a failed proposal, has two blank moving
sites immediately west of the source. They eliminate the need to
check the parity of the quiet time. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (date valid wins)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {p : CTS.Program} {e : Nat} {w : Word}

theorem buffer (p : CTS.Program) (w : Word) (e : Nat) (i : Int)
    (l : -4≤i) (u : i< -2) : frame ((Queue.code p).row w) (date p e) i=false := by
  have z : (panel p).source=(-2:Int) := rfl
  have b := ((panel p).blank 0 _).mp (((panel p).reset (TrackFlag.Walk.index p w e) 0).mpr
    (by simp))
  have y : (panel p).tap 0≤ -5 := by
    have h := (panel p).room
    have a : (panel p).e.site=(0:Int) := rfl
    unfold Tally.Board.tap HeadContact.Train.ray
    rw [Nat.add_zero]
    omega
  rw [TrackFlag.Walk.snapshot]
  exact b.2 _ (by omega) (by omega)

theorem shorter (g : valid p e)
    (b : ∀t,date p e≤t → t<finish p e → view p ((Queue.code p).row w) t=false) :
    wins p w e := by
  have m : finish p e=date p e+span p e := rfl
  have n : 6≤span p e := by unfold span;omega
  have s := spread (n:=span p e-1) (t:=date p e)
    (fun j l => through g (by omega) (by omega)) (fun j l => b _ (by omega) (by omega))
  apply TrackFlag.Walk.recognized g
  intro i l u
  unfold TrackFlag.Walk.ray TrackFlag.Walk.depth TrackFlag.Walk.duration at l u
  by_cases y : -4≤i
  · exact buffer _ _ _ _ y (by omega)
  apply s
  · unfold ray depth span;omega
  unfold ray depth
  omega

end Rule30.TrackPairRead.Single
