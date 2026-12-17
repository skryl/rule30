import Rule30.TrackPairReadNineMotion

/-! Every actual pause is either a licensed opening or is followed
by a constant moving ray for a whole block. -/
namespace Rule30.TrackPairRead.Nine
open Single (span depth finish jump ray distance)
open TrackFlag.Walk (date edge epoch valid within)
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {e t : Nat}

theorem during (a : date p e≤t+6) (b : t≤finish p e+edge p e) : epoch p t=e := by
  have := room p e
  exact (within ..).mpr ⟨.inr (by omega),by omega⟩

theorem before (e : Nat) (p : CTS.Program) :
    path p (date p e-4)=ray p e+3+↑(date p e-4:Nat) := by
  have := room p e
  rw [path,level,during (e:=e) (by omega) (by unfold finish;omega),early (by omega)]
  unfold ray
  omega

theorem through (g : valid p e) (l : date p e-3≤t) (b : t≤finish p e) :
    path p t=ray p e+2+↑t := by
  have f := distance p e
  rw [path,level,during (e:=e) (by omega) (by omega),amount,if_pos ⟨g,l⟩,
    extra,if_neg (by omega)]
  unfold ray
  omega

theorem last (g : valid p e) :
    path p (finish p e+1)=ray p e+1+↑(finish p e+1) := by
  have f := distance p e
  have y := room p e
  have h : date p e≤finish p e := Nat.le_add_right ..
  rw [path,level,during (e:=e) (by omega) (by omega),amount,if_pos ⟨g,by omega⟩,
    block (k:=0) (by simp) (by simp;omega)]
  unfold ray
  omega

theorem paid (h : 0<t) (g : holds p t) (u : epoch p t=e) :
    amount p e (t-1)+1=amount p e t := by
  have a := straddle p (t-1)
  rw [Nat.sub_add_cancel h,u] at a
  rw [holds,path,path,a,level,u] at g
  omega

theorem paused (h : 0<t) (g : holds p t) (u : epoch p t=e) :
    (valid p e ∧ t=date p e-3) ∨
    (finish p e<t ∧ ∀j,j<edge p e → level p (t+j)=level p t) := by
  have a := paid h g u
  have b := room p e
  have f : date p e+6≤finish p e := by unfold finish span;omega
  by_cases q : t≤finish p e
  · left
    rw [amount,amount,extra,extra,if_neg (by omega : ¬finish p e<t-1),
      if_neg (by omega : ¬finish p e<t)] at a
    by_cases z : valid p e
    · simp only [z,true_and] at a
      refine ⟨z,?_⟩
      split at a <;> split at a <;> omega
    simp [z] at a
  have d : t≤finish p e+20*edge p e := by
    by_cases v : finish p e+20*edge p e<t
    · rw [late (by omega),late (by omega)] at a;omega
    omega
  have k (j : Nat) (r : j<edge p e) : epoch p (t+j)=e :=
    (within ..).mpr ⟨.inr (by omega),by omega⟩
  have l (s : Nat) (m : t-1≤s) :
      amount p e s=depth p e+min (jump p e)
        ((if valid p e then 1 else 0)+extra (finish p e) (edge p e) s) := by
    by_cases z : valid p e
    · rw [amount,if_pos ⟨z,by omega⟩,if_pos z]
    simp [amount,z]
  have y := stride (by omega : 0<edge p e) (by omega : finish p e≤t-1)
  rw [Nat.sub_add_cancel h] at y
  rcases y with z|⟨_,z⟩
  · rw [l (t-1) (by omega),l t (by omega),z] at a;omega
  refine .inr ⟨by omega,?_⟩
  intro j r
  rw [level,level,k j r,u,l (t+j) (by omega),l t (by omega),z j r]

end Rule30.TrackPairRead.Nine
