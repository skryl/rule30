import Rule30.TrackFlagWalkRoute

/-! Two stationary steps separated by two ticks occur exactly
three steps before the enabled trial dates. -/
namespace Rule30.TrackFlag.Walk
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {p : CTS.Program} {e t : Nat}

theorem inside (h : date p e≤t+8) (u : t≤finish p e+15) : epoch p t=e := by
  have a := window p e
  exact (within p e t).mpr ⟨.inr (by omega),by omega⟩

theorem near (h : date p e≤t+8) (u : t≤finish p e+15) :
    velocity p t=if pause p e t then 0 else 1 := by
  have a := window p e
  exact relative (inside h u) (by omega)

theorem stationary (n : 0<t) (h : velocity p t=0) :
    date p (epoch p t)≤t+5 ∧ t<finish p (epoch p t)+16 := by
  have a : pause p (epoch p t) t := by
    have f := relative (p:=p) (t:=t) rfl n
    split at f
    · assumption
    omega
  unfold pause first finish duration at a
  unfold finish duration
  split at a <;> omega

def pattern (p : CTS.Program) (t : Nat) :=
  velocity p (t-2)=0 ∧ velocity p t=0

theorem genuine (h : pattern p t) (u : 0<t) :
    valid p (epoch p t) ∧ t=date p (epoch p t)-3 := by
  let e := epoch p t
  obtain ⟨k,b⟩ := stationary u h.2
  have y : pause p e (t-2) ∧ pause p e t := by
    unfold pattern at h
    rw [near (e:=e) (t:=t-2) (by unfold e;omega) (by unfold e;omega),
      relative (e:=e) rfl u] at h
    constructor
    · by_cases f : pause p e (t-2)
      · exact f
      rw [if_neg f] at h
      omega
    by_cases f : pause p e t
    · exact f
    rw [if_neg f] at h
    omega
  change valid p e ∧ t=date p e-3
  have a := window p e
  unfold pause first finish duration at y
  by_cases f : valid p e
  · simp only [if_pos f] at y
    exact ⟨f,by omega⟩
  simp only [if_neg f] at y
  omega

theorem arranged (h : valid p e) : pattern p (date p e-3) := by
  have a := window p e
  have y : date p e≤finish p e := Nat.le_add_right ..
  unfold pattern
  rw [near (e:=e) (t:=date p e-3-2) (by omega) (by omega),
    near (e:=e) (t:=date p e-3) (by omega) (by omega)]
  have v : first p e=date p e-5 := by rw [first,if_pos h]
  rw [if_pos (by unfold pause;omega),
    if_pos (by unfold pause;omega)]
  exact ⟨rfl,rfl⟩

theorem cruising (l : date p e-3≤t) (u : t<finish p e) :
    path p t=ray e+↑t := by
  have a := window p e
  have b := inside (p:=p) (t:=t) (e:=e) (by omega) (by omega)
  rw [path,level,b]
  have y := spacing p e
  rw [amount,if_pos (by omega),if_pos (by omega)]
  unfold ray depth duration
  omega

theorem passes (l : date p e<t) (u : t<finish p e) : velocity p t=1 := by
  have a := window p e
  rw [velocity,cruising (e:=e) (by omega) u,cruising (e:=e) (by omega) (by omega)]
  omega

theorem endAt (p : CTS.Program) (e : Nat) :
    path p (finish p e)=ray e-1+↑(finish p e) ∧ velocity p (finish p e)=0 := by
  have a := window p e
  have b : date p e<finish p e := by unfold finish duration;omega
  have c := inside (p:=p) (t:=finish p e) (e:=e) (by omega) (by omega)
  rw [relative c (by omega),if_pos (by unfold pause;omega),path,level,c]
  have y := spacing p e
  rw [amount,if_pos (by omega),if_pos (by omega)]
  constructor
  · unfold ray depth duration
    omega
  rfl

end Rule30.TrackFlag.Walk
