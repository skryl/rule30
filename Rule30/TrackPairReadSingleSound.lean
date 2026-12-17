import Rule30.TrackPairReadSingleBand

/-! Every alarm belongs to a valid trial. The first marker cannot
fall early, because its succeeding silence would erase the forced
bit two ticks before the strobe. Odd separation supplies the final
tick of clearance. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk (date valid edge epoch within wins)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program} {e u v : Nat} {w : Word}

theorem localize (h : report (view p ((Queue.code p).row w)) v) :
    ∃e u,valid p e ∧ date p e-5≤u ∧ u≤date p e-2 ∧ finish p e≤v ∧
      (v-u)%2=1 ∧ ∀t,u<t → t<v → view p ((Queue.code p).row w) t=false := by
  obtain ⟨z,u,a,k,f,l⟩ := h
  obtain ⟨e,b⟩ := near a
  have y := room p e
  have r : date p e≤finish p e := Nat.le_add_right ..
  have w' : v+2<edge p (e+1) := expires (e:=e) (by rcases b with b|b <;> omega) l
  obtain ⟨t,g,m,d⟩ := license z
  have q : edge p e≤t := by rcases b with b|b <;> omega
  have j := paused (by omega) d ((within ..).mpr ⟨.inr q,by omega⟩)
  rcases b with ⟨c,o,b⟩|b
  · exact ⟨e,u,c,o,b,by rcases j with j|j <;> omega,f,l⟩
  rcases j with j|j <;> omega

theorem window (a : Begins p) (h : report (view p ((Queue.code p).row w)) v) :
    ∃e,valid p e ∧ finish p e+1≤v ∧
      ∀t,date p e≤t → t<v → view p ((Queue.code p).row w) t=false := by
  obtain ⟨e,u,g,l,b,k,f,q⟩ := localize h
  have a' := room p e
  have m : finish p e=date p e+span p e := rfl
  have d : u=date p e-2 := by
    by_cases d : u<date p e-2
    · have y := spread (n:=span p e+1) (t:=date p e-2)
        (fun j l => through g (by omega) (by omega)) (fun j l => q _ (by omega) (by omega))
      have x := y (-1) (by unfold ray depth;omega) (by unfold ray depth;omega)
      rw [one a] at x
      contradiction
    omega
  refine ⟨e,g,?_,fun t l z => q _ (by omega) z⟩
  unfold span at m
  omega

theorem exact (a : Begins p) (h : report (view p ((Queue.code p).row w)) v) :
    ∃e,valid p e ∧ wins p w e ∧ v=finish p e+1 := by
  obtain ⟨e,g,l,b⟩ := window a h
  have m : finish p e=date p e+span p e := rfl
  have s := spread (n:=span p e) (t:=date p e)
    (fun j l => through g (by omega) (by omega)) (fun j l => b _ (by omega) (by omega))
  have y : TrackFlag.Walk.clear ((Queue.code p).row w) (date p e)
      (TrackFlag.Walk.ray e) (TrackFlag.Walk.duration e) := by
    intro i d u
    apply s
    · unfold TrackFlag.Walk.ray TrackFlag.Walk.depth TrackFlag.Walk.duration at d
      unfold ray depth span
      omega
    unfold TrackFlag.Walk.ray TrackFlag.Walk.depth at u
    unfold ray depth
    omega
  refine ⟨e,g,TrackFlag.Walk.recognized g y,?_⟩
  by_cases d : finish p e+1<v
  · have z := spread (n:=span p e+1) (t:=date p e)
      (fun j l => through g (by omega) (by omega)) (fun j l => b _ (by omega) (by omega))
    have r := z (TrackFlag.Walk.ray e+2*↑(TrackFlag.Walk.duration e))
      (by unfold TrackFlag.Walk.ray TrackFlag.Walk.depth ray depth;omega)
      (by unfold TrackFlag.Walk.ray TrackFlag.Walk.depth ray depth;omega)
    rw [TrackFlag.Walk.marker] at r
    contradiction
  omega

end Rule30.TrackPairRead.Single
