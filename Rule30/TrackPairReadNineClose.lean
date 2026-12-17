import Rule30.TrackPairReadNineOpen

/-! The last three samples are front offsets 0, 2 and 3. A single
pause between the last two is enough to produce the closing 100. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open Single (span depth finish Begins tape mark front)
open TrackFlag.Walk (date valid wins)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {p : CTS.Program} {e t : Nat} {w : Word} {r : Int}

theorem arrival (g : valid p e) (h : wins p w e) (l : date p e≤t)
    (a : path p t=r+↑t) (b : Single.ray p e-1≤r) (i : Int)
    (u : r= -2*↑(t-date p e+1:Nat)+i) :
    view p ((Queue.code p).row w) t=front p (t-date p e+1) i := by
  rw [atRay a]
  have x : Shift.same (frame ((Queue.code p).row w) (date p e))
      (frame (panel p).e.seed 1) (Single.ray p e-1) := Single.reset g h
  have f := Shift.forward x (t-date p e) r b
  rw [←Ruler.add,←Ruler.add,Nat.add_sub_of_le l,Nat.add_comm 1 (t-date p e)] at f
  rw [f,front,u]

theorem bright (g : valid p e) (h : wins p w e) :
    view p ((Queue.code p).row w) (finish p e-1)=true := by
  have l : date p e≤finish p e-1 := by unfold finish span;omega
  rw [arrival g h l (through g (by omega) (by omega)) (by omega) 0
    (by unfold Single.ray depth finish span;omega)]
  exact (Single.start ..).1

theorem closeMark (a : Begins p) (g : valid p e) (h : wins p w e) :
    mark (view p ((Queue.code p).row w)) (finish p e-1) := by
  have s : date p e+6≤finish p e := by unfold finish span;omega
  refine ⟨by omega,quiet g h (by omega) (by omega),quiet g h (by omega) (by omega),
    bright g h,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1≤finish p e),
      arrival g h (by omega) (through g (by omega) (by omega)) (by omega) 2
        (by unfold Single.ray depth finish;omega)]
    exact (Single.edgeBits a _ (by omega)).2.1
  rw [show finish p e-1+2=finish p e+1 by omega,
    arrival g h (by omega) (last g) (by omega) 3 (by unfold Single.ray depth finish;omega),
    (Single.edgeBits a _ (by omega)).2.2,decide_eq_false (by unfold finish span;omega)]

theorem exact (a : Begins p) (h : report (view p ((Queue.code p).row w)) t) :
    ∃e,valid p e ∧ wins p w e ∧ t+1=finish p e := by
  obtain ⟨d,h',k,l,q⟩ := sound a h
  have s : date p d+6≤finish p d := by unfold finish span;omega
  refine ⟨d,h',k,?_⟩
  by_cases y : finish p d-1<t
  · have i := q _ (by omega) y
    rw [bright h' k] at i;contradiction
  omega

end Rule30.TrackPairRead.Nine
