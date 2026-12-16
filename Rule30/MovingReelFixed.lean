import Rule30.MovingReelWall

/-! A single stationary word for both outcomes of the generated
two-layer gate. The same two periodic backgrounds work for every
input and every finite choice of delay. -/
namespace Rule30.MovingReel

variable {a b c d e : Bool} {n t : Nat}

theorem finiteSeed.trace (a b c d e : Bool) (n t : Nat) (l : t<period*cutoff n) :
    run (station (finiteSeed a b c d e n)) t (-948)=
    run (station (generated a b c d e (delay n))) t (-948) := by
  let y := station (finiteSeed a b c d e n)
  let z : Row := fun i => if i<0 then supply (delay n) 0 i else y i
  obtain ⟨g,u⟩ := finiteSeed.start a b c d e n
  have h : Station z (delay n) 0 (initial a b c d e) := by
    refine ⟨fun _ r => if_pos r,?_⟩
    intro i w
    rw [u i w]
    exact (if_neg (by omega : ¬(0:Int)+↑i<0)).symm
  rw [←h.trace (generated.station a b c d e (delay n)) t]
  have f : delay n (0+cutoff n)=clearStep := by
    rw [Nat.zero_add,delay,cutoff,if_neg (by omega),burst,
      if_neg (by omega),if_neg (by omega)]
  apply light_cone
  intro i j _
  unfold z
  split
  · rename_i r
    exact (g i r).trans (assemble.same f i (by omega) r)
  rfl

theorem finiteSeed.late (g : reports (finiteSeed a b c d e n) t) : 103081≤t := by
  have l := finiteSeed.before _ _ _ _ _ _ _ g
  have f : watch (station (generated a b c d e (delay n))) (t+8*period-103081) := by
    intro i u
    rw [←finiteSeed.trace _ _ _ _ _ _ _ (by unfold settled period at *;omega)]
    exact g.endMark i u
  obtain ⟨k,q,v⟩ := ((generated.station a b c d e (delay n)).sounded _).mp f
  obtain ⟨r,_,_⟩ := (snapshot.active _ _ _).mp v
  unfold moment period release at *
  omega

theorem finiteSeed.compare (a b c d e : Bool) (n t : Nat) (j : 103081≤t)
    (l : t+110255<settled n) :
    reports (finiteSeed a b c d e n) t ↔ reports (generated a b c d e (delay n)) t := by
  unfold reports
  apply forall_congr'
  intro i
  have h := finiteSeed.trace a b c d e n (t+i.val-103081) (by unfold settled at l;omega)
  rw [station.sensor,station.sensor,show 103081+(t+i.val-103081)=t+i.val by omega] at h
  rw [h]

theorem finiteSeed.alarm (a b c d e : Bool) (n t : Nat) :
    reports (finiteSeed a b c d e n) t ↔ t=startMark n ∧
      rule (rule a b c) (rule b c d) (rule c d e)=false := by
  constructor
  · intro h
    exact (generated.alarm _ _ _ _ _ _ _).mp
      ((finiteSeed.compare _ _ _ _ _ _ _ (finiteSeed.late h)
        (finiteSeed.before _ _ _ _ _ _ _ h)).mp h)
  rintro ⟨rfl,h⟩
  apply (finiteSeed.compare _ _ _ _ _ _ _ (by unfold startMark;omega)
    (by unfold startMark moment settled cutoff period;omega)).mpr
  exact (generated.alarm _ _ _ _ _ _ _).mpr ⟨rfl,h⟩

theorem finiteSeed.physical (a b c d e : Bool) (n t : Nat) :
    let x := finiteSeed a b c d e n
    reports x t ↔ t=startMark n ∧ run x 103095 (-47578)=false := by
  dsimp only
  rw [finiteSeed.alarm,(finiteSeed.pin a b c d e n).2.2.2]
  rfl

end Rule30.MovingReel
