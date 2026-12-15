import Rule30.WatchHeadCanalPriorityGuard

/-! The physical detector has already fired at short separations
by the time an enabled appending command would finish. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
open Common (copy)

variable (n : Nat) (a b : Bool)

theorem resetLater (v : Bool) :
    trial (board n a b) (site n+49) v=board n a v := by
  have h : board n a b (site n+49)=b := by
    have l := installed n a b 0
    rw [Int.natCast_zero,Int.add_zero] at l
    exact l.trans (by cases a <;> cases b <;> decide +kernel)
  have q := identity (board n a b) (site n+49)
  rw [h] at q
  cases b <;> cases v
  · exact q
  · rw [later,flip,h]
    rfl
  · rw [later,flip]
    funext i
    by_cases u : i=site n+49
    · subst i
      rw [trial,if_pos rfl]
      have e := installed n a false 0
      rw [Int.natCast_zero,Int.add_zero] at e
      rw [e]
      cases a <;> decide +kernel
    simp [trial,u]
  exact q

theorem independent (u v w : Bool) :
    let x := trial (trial (board n a b) (site n+60) u) (site n+49) v
    Watched.alarm.eventually (trial (run x 54) (site n+103) w) ↔
      u=false ∨ (v=true ∧ w=true) := by
  rw [resetFirst,resetLater]
  simpa only [after,Bool.not_eq_true'] using trialVerdict n (!u) v w

theorem firstBeforeWrite (l : n≤45) :
    let c := sender n true b
    c.Mark 2 0 (c.row 0) ∧
    Watched.Control.First c.x (297+129*n) ∧
    ∀ d, c.RawMove (Fast.shape copy) (c.row 0) d → 297+129*n<c.P*d := by
  intro c
  refine ⟨(firstHead n true b).1.mpr rfl,
    fires (first n true b (.inl rfl) n),?_⟩
  intro d h
  have g : d=3073 := ((firstHead n true b).2.2 d).mp h
  rw [g,show c.P=2 from rfl]
  omega

theorem nextBeforeWrite (l : n≤44) :
    let c := sender n false true
    ¬c.Mark 2 0 (c.row 0) ∧ ¬c.Mark 2 0 (c.row 3) ∧ c.Mark 2 0 (c.row 27) ∧
    Watched.Control.First c.x (583+129*n) ∧
    ∀ d, c.RawMove (Fast.shape copy) (c.row 27) d → 583+129*n<c.P*(27+d) := by
  intro c
  refine ⟨mt (firstHead n false true).1.mp (by decide),
    (visits n true).2.2.1,(secondHead n true).1.mpr rfl,
    fires (first n false true (.inr rfl) n),?_⟩
  intro d h
  have g : d=3136 := ((secondHead n true).2.2.2 d).mp h
  rw [g,show c.P=2 from rfl]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority
