import Rule30.TrackFlagSlateRoute

/-! Motion classification. Any pause beyond an enabled opening lies
in the short departure cluster. The segment after that cluster stays
on one ray through a long enough interval to force a nonblank pair. -/
namespace Rule30.TrackFlag.Walk.Feed
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {p : CTS.Program} {e t : Nat}

theorem moves (g : 0<t) : velocity p t=0 ∨ velocity p t=1 := by
  have a := speed p (t-1)
  rw [Nat.sub_add_cancel g] at a
  unfold velocity
  omega

theorem stationary (g : 0<t) (v : velocity p t=0) (u : epoch p t=e) :
    (valid p e ∧ t=date p e-3) ∨ finish p e<t ∧ t≤finish p e+8 := by
  have y := straddle p (t-1)
  rw [Nat.sub_add_cancel g,u] at y
  have a : level p t=amount p e t := by rw [level,u]
  rw [velocity,path,path,y,a] at v
  by_cases f : finish p e<t
  · right
    by_cases h : t≤finish p e+8
    · exact ⟨f,h⟩
    rw [late (by omega),late (by omega)] at v
    omega
  left
  have j : t-1≤finish p e := by omega
  have x : t≤finish p e := by omega
  unfold amount at v
  rw [Nat.sub_eq_zero_of_le j,Nat.sub_eq_zero_of_le x,show travel (Glide.P p) e 0=0 by simp [travel]] at v
  by_cases h : valid p e
  · refine ⟨h,?_⟩
    simp only [h,true_and] at v
    split at v <;> split at v <;> omega
  simp only [h,false_and,if_false] at v
  omega

theorem through (g : valid p e) (l : date p e-3≤t) (u : t≤finish p e) :
    path p t=ray e-1+↑t := by
  have a := inside (p:=p) (e:=e) (t:=t) (by omega) (by omega)
  rw [path,level,a,amount,if_pos ⟨g,l⟩,Nat.sub_eq_zero_of_le u,show travel (Glide.P p) e 0=0 by simp [travel]]
  unfold ray
  omega

theorem opening (g : valid p e) : velocity p (date p e-3)=0 := by
  have y := age p e
  have a : date p e≤finish p e := Nat.le_add_right ..
  have b := inside (p:=p) (e:=e) (t:=date p e-3-1) (by omega) (by omega)
  rw [velocity,through g (Nat.le_refl _) (by omega),path,level,b,early (by omega)]
  unfold ray
  omega

theorem endAt (g : valid p e) :
    path p (finish p e+1)=ray e-2+↑(finish p e+1:Nat) := by
  have a : date p e≤finish p e := Nat.le_add_right ..
  have b := inside (p:=p) (e:=e) (t:=finish p e+1) (by omega) (by omega)
  rw [path,level,b,amount,if_pos ⟨g,by omega⟩,show finish p e+1-finish p e=1 by omega,
    show travel (Glide.P p) e 1=1 by simp [travel]]
  unfold ray
  omega

theorem secondAt (g : valid p e) :
    path p (finish p e+2)=
      (if Slate.signal e then ray e-3 else ray e-2)+↑(finish p e+2:Nat) := by
  have a : date p e≤finish p e := Nat.le_add_right ..
  have b := inside (p:=p) (e:=e) (t:=finish p e+2) (by omega) (by omega)
  rw [path,level,b,amount,if_pos ⟨g,by omega⟩,show finish p e+2-finish p e=2 by omega]
  unfold valid at g
  cases z : Slate.signal e <;> simp [ray,travel,z,g] <;> omega

theorem after (l : finish p e+8≤t) (u : t<edge p (e+1)) :
    path p t=ray (e+1)+↑t := by
  have a := window p e
  have b : date p e≤finish p e := Nat.le_add_right ..
  have h := (within p e t).mpr ⟨.inr (by omega),u⟩
  rw [path,level,h,late l]
  unfold ray
  omega

theorem sameEpoch (g : date p e≤t+3) (u : t<edge p (e+1)) :
    epoch p t=e := by
  have a := window p e
  exact (within p e t).mpr ⟨.inr (by omega),u⟩

end Rule30.TrackFlag.Walk.Feed
