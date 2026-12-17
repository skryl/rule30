import Rule30.TrackPairReadSingle

/-! One opening pause and a short cluster of departure pauses.
They never change the path in response to a measurement. -/
namespace Rule30.TrackPairRead.Single
open TrackFlag.Walk (date valid edge epoch within reaches growth)
set_option Elab.async false
set_option maxHeartbeats 2300000

def amount (p : CTS.Program) (e t : Nat) :=
  depth p e+min (jump p e)
    ((if valid p e ∧ date p e-3≤t then 1 else 0)+(t-(finish p e+1)))
def level (p : CTS.Program) (t : Nat) := amount p (epoch p t) t
def path (p : CTS.Program) (t : Nat) : Int := ↑t-2-↑(level p t)
def view (p : CTS.Program) (x : Row) (t : Nat) := run x t (path p t)
def holds (p : CTS.Program) (t : Nat) := path p t=path p (t-1)

variable {p : CTS.Program} {e t : Nat}

theorem early (h : t<date p e-3) : amount p e t=depth p e := by
  have f : date p e≤finish p e := Nat.le_add_right ..
  rw [amount,if_neg (fun v => Nat.not_le_of_lt h v.2),show t-(finish p e+1)=0 by omega]
  simp

theorem late (h : finish p e+21≤t) : amount p e t=depth p (e+1) := by
  have f := distance p e
  rw [amount,Nat.min_eq_left (by omega),f.2.2]

theorem straddle (p : CTS.Program) (t : Nat) :
    level p t=amount p (epoch p (t+1)) t := by
  let e := epoch p t
  let d := epoch p (t+1)
  have a := (within p e t).mp rfl
  have u : e≤d := by
    by_cases y : d<e
    · have b := (reaches p d t).mpr y
      have c := (within p d (t+1)).mp rfl
      omega
    omega
  by_cases h : d=e
  · exact congrArg (fun k => amount p k t) h.symm
  have g := (reaches p e (t+1)).mpr (show e<d by omega)
  have q : t+1=edge p (e+1) := by omega
  have m : d=e+1 := (within p _ _).mpr ⟨.inr (by omega),by
    have f := growth p (e+1)
    omega⟩
  change amount p e t=amount p d t
  rw [m]
  have y := room p e
  have z := room p (e+1)
  rw [late (by omega),early (by omega)]

theorem speed (p : CTS.Program) (t : Nat) :
    path p (t+1)=path p t ∨ path p (t+1)=path p t+1 := by
  let e := epoch p (t+1)
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [path,path,straddle p t,level]
  unfold amount
  unfold e at *
  by_cases h : valid p (epoch p (t+1))
  · simp only [h,true_and]
    repeat' split
    all_goals omega
  simp only [h,false_and,if_false]
  omega

theorem paused (g : 0<t) (v : holds p t) (u : epoch p t=e) :
    (valid p e ∧ t=date p e-3) ∨ finish p e+2≤t ∧ t≤finish p e+21 := by
  have y := straddle p (t-1)
  rw [Nat.sub_add_cancel g,u] at y
  have a : level p t=amount p e t := by rw [level,u]
  rw [holds,path,path,y,a] at v
  by_cases b : finish p e+21<t
  · rw [late (by omega),late (by omega)] at v;omega
  by_cases k : finish p e+2≤t
  · exact .inr ⟨k,by omega⟩
  unfold amount at v
  by_cases r : valid p e
  · simp only [r,true_and] at v
    repeat' split at v
    all_goals exact .inl ⟨r,by omega⟩
  simp only [r,false_and,if_false] at v
  omega

theorem during (a : date p e≤t+8) (b : t≤finish p e+30) : epoch p t=e := by
  have := room p e
  exact (within ..).mpr ⟨.inr (by omega),by omega⟩

theorem before (e : Nat) (p : CTS.Program) :
    path p (date p e-4)=ray p e+↑(date p e-4:Nat) := by
  have := room p e
  rw [path,level,during (e:=e) (by omega) (by unfold finish;omega),early (by omega)]
  unfold ray
  omega

theorem through (g : valid p e) (l : date p e-3≤t) (b : t≤finish p e+1) :
    path p t=ray p e-1+↑t := by
  have f := distance p e
  rw [path,level,during (e:=e) (by omega) (by omega),amount,if_pos ⟨g,l⟩]
  unfold ray
  omega

theorem after (g : valid p e) (j : Nat) (l : j≤2) :
    path p (finish p e+1+j)=ray p e-1-↑j+↑(finish p e+1+j) := by
  have f := distance p e
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [path,level,during (e:=e) (by omega) (by omega),amount,if_pos ⟨g,by omega⟩]
  unfold ray
  omega

theorem coast (a : finish p e+21≤t) (b : t<edge p (e+1)) :
    path p t=ray p (e+1)+↑t := by
  have h := room p e
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [path,level,(within ..).mpr ⟨.inr (by omega : edge p e≤t),b⟩,late a]
  unfold ray
  omega

end Rule30.TrackPairRead.Single
