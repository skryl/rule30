import Rule30.WatchHeadCanalMeterThirteenFire

/-! At a pair contact the second queue bit alone selects the next head.
The two vertical traces are both determined through their first missed high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen

variable {x : Row} {b : Bool}

theorem paired (a : Stored x b) : Pair x b := by
  have p : x (-11)=true := (a.2 29 (by decide)).symm.trans (by cases b <;> decide)
  have u : x (-7)=true := (a.2 33 (by decide)).symm.trans (by cases b <;> decide)
  have h : x (-6)=true := (a.2 34 (by decide)).symm.trans (by cases b <;> decide)
  have t : x (-2)=b := (a.2 38 (by decide)).symm.trans (by cases b <;> decide)
  simp [Pair,tape,bits,wait,p,u,h,t]

theorem reread (a : Stored x b) : Single (run x 6) b := by
  have h := a.begin.flow (by cases b <;> decide) (t:=6) (by cases b <;> decide)
  obtain ⟨i,e,r⟩ := h.2
  obtain ⟨p,v⟩ := reading b
  obtain ⟨f,g,k⟩ := v i e
  have o : run x 6 (-11)=true := (r 29 (by omega)).symm.trans f
  have s : run x 6 (-7)=false := (r 33 (by omega)).symm.trans g
  have n : run x 6 (-6)=b := (r 34 p).symm.trans k
  simp [Single,tape,bits,wait,o,s,n]

theorem controls (a : Stored x b) (u : Bool) :
    Pair (trial x (-2) u) u ∧ Single (run (trial x (-2) u) 6) u :=
  ⟨paired (a.set u),reread (a.set u)⟩

theorem occupancy (a : Stored x false) :
    (∀i<13,run x i (-11)=beat 11 (7+i)) ∧ run x 13 (-11)=false := by
  have h (i : Nat) (l : i≤13) :
      run x i (-11)=(if i=13 then false else beat 11 (7+i)) := by
    obtain ⟨j,e,r⟩ := (a.begin.flow (by decide) (t:=i) (by change _≤54;omega)).2
    obtain ⟨v,g⟩ := present ⟨i,by omega⟩
    exact (r 29 v).symm.trans (g j e)
  refine ⟨fun i l => ?_,(h 13 (by decide)).trans (by decide)⟩
  rw [h i (by omega),if_neg (by omega)]

theorem monitor (a : Stored x false) :
    (∀i<54,run x i (-26)=beat 26 (7+i)) ∧ run x 54 (-26)=false := by
  refine ⟨fun i l => ?_,a.signal.2⟩
  rw [a.signal.1 i l]
  unfold Meter.beat beat ground field
  rw [show (12+(19+i))%13=(11+(7+i))%13 by omega]

theorem emptied (a : Stored x false) : tape (run x 13)=[] := by
  simp [tape,bits,(occupancy a).2]

theorem Fire.drain (a : Fire x) : Drain (run x) 0 := by
  have h := a.write
  refine ⟨singleton a.1,a.2,paired h,?_,?_⟩
  · rw [show 13*0+13=7+6 by decide,run_add]
    exact reread h
  rw [show 13*0+20=7+13 by decide,run_add]
  exact emptied h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
