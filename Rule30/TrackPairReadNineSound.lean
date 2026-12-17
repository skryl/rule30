import Rule30.TrackPairReadNineKey

/-! No lower bound on the time between marks beyond three zeros,
and no parity condition. A report still implies a genuine history. -/
namespace Rule30.TrackPairRead.Nine
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Single (span depth finish ray mark Begins)
open TrackFlag.Walk (date edge epoch valid wins)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2700000

variable {p : CTS.Program} {e t u v : Nat} {w : Word}

theorem localize (h : report (view p ((Queue.code p).row w)) v) :
    ∃e u,valid p e ∧ u≤date p e-2 ∧ finish p e≤v+1 ∧
      ∀j,u<j → j<v → view p ((Queue.code p).row w) j=false := by
  obtain ⟨z,u,a,k,q⟩ := h
  obtain ⟨t,b,c,y⟩ := license a
  obtain ⟨s,d,f,r⟩ := license z
  let e := epoch p t
  have l := a.1
  have g : 0<t := by omega
  rcases paused g y (show epoch p t=e from rfl) with ⟨v',o⟩|⟨_,m⟩
  · have i := room p e
    refine ⟨e,u,v',by omega,?_,q⟩
    by_cases j : s≤finish p e
    · have m := paused (by omega) r (during (e:=e) (by omega) (by omega))
      rcases m with m|m <;> omega
    omega
  exact False.elim (coast (show epoch p t=e from rfl) m (by omega)
    (Nat.le_trans (separate (by omega) r m) f) q)

theorem window (a : Begins p) (h : report (view p ((Queue.code p).row w)) v) :
    ∃e,valid p e ∧ finish p e≤v+1 ∧
      ∀t,date p e≤t → t<v → view p ((Queue.code p).row w) t=false := by
  obtain ⟨e,u,g,l,b,q⟩ := localize h
  have z := room p e
  have m : finish p e=date p e+span p e := rfl
  have d : u=date p e-2 := by
    by_cases d : u<date p e-2
    · have y := spread (n:=span p e) (t:=date p e-2)
        (fun j l => through g (by omega) (by omega)) (fun j l => q _ (by omega) (by omega))
      have x := y (-1) (by unfold Single.ray depth span;omega) (by unfold Single.ray depth;omega)
      rw [Single.one a] at x
      contradiction
    omega
  exact ⟨e,g,b,fun t l r => q _ (by omega) r⟩

theorem sound (a : Begins p) (h : report (view p ((Queue.code p).row w)) v) :
    ∃e,valid p e ∧ wins p w e ∧ finish p e≤v+1 ∧
      ∀t,date p e≤t → t<v → view p ((Queue.code p).row w) t=false := by
  obtain ⟨e,g,l,b⟩ := window a h
  have m : finish p e=date p e+span p e := rfl
  have n : 6≤span p e := by unfold span;omega
  have s := spread (n:=span p e-2) (t:=date p e)
    (fun j l => through g (by omega) (by omega)) (fun j l => b _ (by omega) (by omega))
  refine ⟨e,g,TrackFlag.Walk.recognized g ?_,l,b⟩
  intro i d u
  unfold TrackFlag.Walk.ray TrackFlag.Walk.depth TrackFlag.Walk.duration at d u
  by_cases z : -4≤i
  · exact Single.buffer _ _ _ _ z (by omega)
  apply s
  · unfold Single.ray depth span;omega
  unfold Single.ray depth;omega

end Rule30.TrackPairRead.Nine
