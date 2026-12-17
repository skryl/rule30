import Rule30.TrackPairReadNine

/-! Speed and the exact location of all possible pauses. -/
namespace Rule30.TrackPairRead.Nine
open Single (span depth finish jump ray distance)
open TrackFlag.Walk (date edge epoch valid within reaches)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {e t b f : Nat}

theorem stride (g : 0<b) (l : f≤t) :
    extra f b (t+1)=extra f b t ∨
    (extra f b (t+1)=extra f b t+1 ∧
      ∀j,j<b → extra f b (t+1+j)=extra f b (t+1)) := by
  by_cases a : f=t
  · subst t
    right
    have v : extra f b (f+1)=1 := block (k:=0) (by simp) (by simp;omega)
    rw [v,extra,if_neg (by omega)]
    refine ⟨rfl,?_⟩
    intro j h
    exact block (k:=0) (by simp;omega) (by simp;omega)
  obtain ⟨k,u,v⟩ := slice g (by omega : f<t)
  rw [block u v]
  by_cases w : t+1≤f+(k+1)*b
  · exact .inl (block (k:=k) (by omega) w)
  right
  have h (j : Nat) (r : j<b) : extra f b (t+1+j)=1+(k+1) :=
    block (k:=k+1) (by omega) (by rw [Nat.succ_mul];omega)
  rw [show extra f b (t+1)=1+(k+1) from h 0 g]
  exact ⟨by omega,h⟩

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
  have m : d=e+1 := (within ..).mpr ⟨.inr (by omega),by
    have f := TrackFlag.Walk.growth p (e+1)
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
  have z := room p e
  rw [path,path,straddle p t]
  rw [level]
  change ((↑(t+1:Nat):Int)+1-↑(amount p e (t+1))=(↑t:Int)+1-↑(amount p e t)) ∨ ((↑(t+1:Nat):Int)+1-↑(amount p e (t+1))=(↑t:Int)+1-↑(amount p e t)+1)
  unfold amount
  have b : extra (finish p e) (edge p e) (t+1)=extra (finish p e) (edge p e) t ∨
      (finish p e≤t ∧ extra (finish p e) (edge p e) (t+1)=extra (finish p e) (edge p e) t+1) := by
    by_cases l : finish p e≤t
    · rcases stride (by omega : 0<edge p e) l with c|c
      · exact .inl c
      exact .inr ⟨l,c.1⟩
    exact .inl (by rw [extra,extra,if_neg (by omega),if_neg (by omega)])
  by_cases a : valid p e
  · simp only [a,true_and]
    split <;> split <;> omega
  simp only [a,false_and,if_false]
  omega

end Rule30.TrackPairRead.Nine
