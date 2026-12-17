import Rule30.TrackFlagSoloOpen

/-! Matching, aligned trials produce both markers. All
observations use the original unedited orbit. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open Queue (panel)
open TrackFlag.Walk (epoch edge within reaches growth cover)
open TrackFlag.Walk.Feed (date valid wins snapshot winning)
open Single (Begins)
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {e : Nat} {w : Word}

theorem fromWest (g : valid p e) (h : wins w e) (t : Nat) (i : Int) (l : ray e-6≤i) :
    frame ((Queue.code p).row w) (date p e+t) i=frame (panel p).e.seed (1+t) i := by
  have r := Serial.deep (panel p) (TrackFlag.Walk.exponent e)
  have z : (panel p).source=(-2:Int) := rfl
  have x : Shift.same (frame ((Queue.code p).row w) (date p e)) (frame (panel p).e.seed 1)
      (ray e-6) := by
    intro i l
    have q : (panel p).tap (TrackFlag.Walk.exponent e)<i := by
      have := big g
      have := small e
      unfold ray depth span at l
      unfold TrackFlag.Walk.exponent at r ⊢
      omega
    have u := (panel p).periodic 0 (TrackFlag.Walk.exponent e) 3 i q
    rw [Nat.zero_add,Nat.mul_comm _ 3,(panel p).fromSeed 0,Nat.mul_zero,Nat.zero_add] at u
    rw [TrackFlag.Walk.Feed.snapshot,TrackFlag.Walk.Feed.winning g h]
    exact u
  have f := Shift.forward x t i l
  rwa [←Ruler.add,←Ruler.add] at f

theorem arrival (g : valid p e) (h : wins w e) (j : Nat) (b : j≤2) :
    view p ((Queue.code p).row w) (finish p e+1+j)=Single.front p (span e+2+j) (↑j+1) := by
  -- The departure taps are two cells farther west than the opening.
  rw [atRay (after g j (by omega))]
  have f := fromWest g h (span e+1+j) (ray e-1-↑j) (by omega)
  rw [show date p e+(span e+1+j)=finish p e+1+j by unfold finish;omega,
    show 1+(span e+1+j)=span e+2+j by omega] at f
  rw [f,Single.front,show ray e-1-↑j= -2*↑(span e+2+j:Nat)+(↑j+1) by unfold ray depth;omega]

theorem closeMark (a : Begins p) (g : valid p e) (h : wins w e) :
    Single.mark (view p ((Queue.code p).row w)) (finish p e+1) := by
  have z := room p e
  have u : date p e+6≤finish p e := by unfold finish span;omega
  refine ⟨by omega,quiet g h _ (by omega) (by omega),quiet g h _ (by omega) (by omega),?_,?_,?_⟩
  · exact (arrival g h 0 (by decide)).trans (Single.edgeBits a _ (by omega)).1
  · exact (arrival g h 1 (by decide)).trans (Single.edgeBits a _ (by omega)).2.1
  rw [arrival g h _ (by decide),show ((↑(2:Nat):Int)+1)=3 by decide,
    (Single.edgeBits a _ (by omega)).2.2,decide_eq_false (by unfold span;omega)]

theorem accepts (a : Begins p) (g : valid p e) (h : wins w e)
    (v : tape p w e (ray e)=true) :
    Single.alarm (view p ((Queue.code p).row w)) (finish p e+3) := by
  have b := room p e
  have d := big g
  have f : finish p e=date p e+span e := rfl
  unfold span at f
  have u := openMark a g h v
  rw [Single.alarm,show finish p e+3-2=finish p e+1 by omega]
  refine ⟨by omega,closeMark a g h,date p e-2,u,by omega,by omega,?_⟩
  intro t l k
  by_cases z : date p e≤t
  · exact quiet g h t z (by omega)
  rw [show t=date p e-2+1 by omega]
  exact u.2.2.2.2.1

end Rule30.TrackPairRead.Solo
