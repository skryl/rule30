import Rule30.WatchHeadCanalHarvestTime
import Rule30.WatchHeadCanalSproutLost
import Rule30.WatchHeadCanalEastPath

/-! A causal check. The early unmarked write controls the report.
At the final mark the signal is already arriving far to its west.
Even an arbitrary change from the final moving tap upward cannot
affect the first report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest

variable (n m : Nat) (b : Bool)

theorem earlyLost (t : Nat) (l : t≤trigger m b) :
    let q := Wire.sender n true true b
    ¬q.Mark 5 3 (Fork.viewed q 7 t (trigger m b-t)) := by
  intro q
  have e : t+(trigger m b-t)=q.P*elapsed m b := by rw [Nat.add_sub_of_le l];rfl
  exact Fork.noEarlierMark (atEnd n m b) (by unfold count;omega) (by decide)
    (Fork.contrast (r:=7) e)

theorem early :
    let q := Wire.sender n true true b
    let j := Wire.last true b
    let t := 8*j
    q.E+j=Queue.launch 6 [true] ∧
    q.row j (q.tap 7)=true ∧
    q.RawMove (Fast.shape (prog m true)) (q.row j) (cost (prog m true) 6 true []) ∧
    ¬q.Mark 5 3 (q.row j) ∧
    ¬Watched.alarm.eventually (Fork.cut q 7 3080) ∧
    ¬Watched.alarm.eventually (Fork.cut q 7 t) ∧
    ¬q.Mark 5 3 (Fork.viewed q 7 3080 (trigger m b-3080)) ∧
    ¬q.Mark 5 3 (Fork.viewed q 7 t (trigger m b-t)) := by
  intro q j t
  have e := (Wire.finalMove n true b).2.2.2.2
  have v := (Wire.veto n b).2.2.2
  have l : t≤trigger m b := by
    have g := scale m
    cases b <;> simp [t,j,trigger,elapsed,age,Wire.last,Wire.first,Wire.second] <;> omega
  refine ⟨e,Wire.generated n true b,(q.rawMove (loaded n m true true b) e _).mpr rfl,
    ?_,v.2,v.1,earlyLost n m b _ (Nat.le_trans ?_ l),earlyLost n m b _ l⟩
  · rintro ⟨k,w,h,r⟩
    have g := (q.parsed e k (true::w)).mp r
    rw [g.1] at h
    contradiction
  cases b <;> decide

set_option maxRecDepth 5000 in
theorem distant :
    let q := Wire.sender n true true b
    245<East.position q (3*count m) (elapsed m b) := by
  intro q
  have e : q.x=(Wire.encode n).row [true,true,b] := (Wire.installed n true true b).symm
  have h := (East.clock (Wire.encode n) e).live (atEnd n m b) (by decide)
  have w : (Wire.encode n).left.bits.length=533 := by
    change wall.bits.length=533
    exact List.length_ofFn (f:=fun i : Fin 533 => ground 0 i.val)
  rw [w] at h
  change site n+1+↑(8*span m:Nat)≤East.position q (3*count m) (elapsed m b)+
    ↑(533:Nat)+↑(8*q.E:Nat) at h
  have g : q.E=age b := startAge n b
  rw [g] at h
  have s := scale m
  unfold site at h
  cases b <;> simp only [age,if_true,Bool.false_eq_true,if_false] at h <;> omega

theorem committed {y : Row}
    (g : East.Far (run (Wire.place (distance m) true true b) (trigger m b)) y
      (East.position (Wire.sender (distance m) true true b) (3*count m) (elapsed m b))) :
    Watched.Control.First y (delay m b) := by
  have u := bounds m b
  have e := distant (distance m) m b
  have h : Watched.Control.First (Wire.place (distance m) true true b)
      (Wire.stamp (distance m) b) := Wire.timing (distance m) true true b
  have p : Watched.alarm.start+↑Watched.alarm.pattern.length+↑(delay m b)≤
      East.position (Wire.sender (distance m) true true b) (3*count m) (elapsed m b) := by
    change (0:Int)+↑(2:Nat)+↑(delay m b)≤_
    omega
  constructor
  · apply (g.same Watched.alarm p (Nat.le_refl _)).mp
    rw [←run_add,u.2.2]
    exact h.1
  intro j l f
  have z := (g.same Watched.alarm p (Nat.le_of_lt l)).mpr f
  rw [←run_add] at z
  exact h.2 _ (by omega) z

theorem late :
    let q := Wire.sender (distance m) true true b
    let t := trigger m b
    let r := 3*count m+1
    ¬q.Mark 5 3 (Fork.viewed q r t 0) ∧
    Watched.Control.First (Fork.cut q r t) (delay m b) := by
  intro q t r
  refine ⟨(timed (distance m) m b).2.2.2.2.2,committed m b ?_⟩
  intro i h
  have l : i<q.tap r+↑t := h
  rw [Fork.cut,flip,trial,if_neg (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harvest
