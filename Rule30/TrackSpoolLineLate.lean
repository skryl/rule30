import Rule30.TrackSpoolLineCode

/-! The width mark by itself can release a westbound triple. On a
marked live run this happens exactly 125 ticks after the comparison
deadline. An unbounded search for 000 therefore fails for this
particular marked implementation. -/
namespace Rule30.TrackSpool.Line
set_option Elab.async false

def defect := Window.setAt (Pulse.base 0) 0 false

theorem isolated (d : Nat) :
    Pulse.atSite (marked d true) (center d+30)=defect := by
  funext i
  simp only [Pulse.atSite,marked,blank,Window.setAt,defect,Window.setAt,
    show center d+30+i=center d+30 ↔ i=0 by omega]
  split
  · rfl
  rw [Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  omega

theorem afterTwo : Loop.Prefix (Pulse.atSite (run defect 2) 1) := by
  intro i l
  by_cases p : i< -3
  · have e : ∀ j : Int,j<0 → defect j=Pulse.base 0 j := by
      intro j h
      rw [defect,Window.setAt,if_neg (by omega)]
    rw [Pulse.atSite,Window.upstream e _ _ (by omega),Pulse.travel,Pulse.base,Loop.marker,
      if_neg (by omega),if_neg (by omega),Loop.bg]
    apply decide_eq_decide.mpr
    omega
  rcases show i= -1 ∨ i= -2 ∨ i= -3 by omega with rfl|rfl|rfl <;> decide +kernel

theorem released (d : Nat) :
    Loop.Prefix (Pulse.atSite (run (marked d true) 2) (center d+31)) := by
  intro i l
  have p := afterTwo i l
  rw [Pulse.atSite,←isolated d,Pulse.translated,
    show center d+30+(1+i)=center d+31+i by omega] at p
  exact p

theorem lateHit (d : Nat) : Pulse.reports (marked d true) (horizon d+125) := by
  let m := 10*Front.age (target d)+31
  have p := released d
  rw [show center d+31=↑m+2 by unfold center m;omega] at p
  have q := Pulse.first (d:=m) p
  have a := Front.positive (target d)
  have h : 2+3*m=horizon d+125 := by
    change 2+3*m=30*Front.age (target d)-30+125
    unfold m;omega
  rw [←h,Pulse.reports,run_add]
  refine ⟨q.1,?_⟩
  intro t l
  by_cases u : t<2

  · have g : ∀ i : Int,i<center d+30 → marked d true i=Pulse.base (center d-10) i := by
      intro i e
      rw [marked,Window.setAt,if_neg (by omega),blank]
    rw [Pulse.hit,Pulse.mark,Window.upstream g _ _ (by unfold center;omega),
      Window.upstream g _ _ (by unfold center;omega),Window.upstream g _ _ (by unfold center;omega)]
    exact Pulse.quiet _ _ _
  have w := q.2 (t-2) (by omega)
  rw [←run_add,show 2+(t-2)=t by omega] at w
  exact w

theorem firstHit (d : Nat) (b : Bool) :
    Pulse.reports (marked d b) (horizon d+if b then 125 else 0) := by
  cases b
  · exact ⟨(test d false).2.mpr rfl,(test d false).1⟩
  exact lateHit _

theorem falsePositive (d : Nat) :
    Lanes.signal.eventually (marked d true) ∧ ¬Halts CTS.next CTS.halted (source d true) :=
  ⟨⟨_,(Lanes.detects _).mpr (lateHit d).1⟩,by rw [halt];decide⟩

/-- A two-phase observer can classify the first arrival without
knowing d. It needs memory of whether there was an earlier hit. -/
theorem firstEven (d : Nat) (b : Bool) :
    (∃ t,Pulse.reports (marked d b) t ∧ t%2=0) ↔ Halts CTS.next CTS.halted (source d b) := by
  rw [halt]
  have h := firstHit d b
  have p : horizon d%2=0 := by change (30*Front.age (target d)-30)%2=0;omega
  constructor
  · rintro ⟨t,u,r⟩
    have e : t=horizon d+if b then 125 else 0 := by
      rcases Nat.lt_trichotomy t (horizon d+if b then 125 else 0) with a|a|a
      · exact False.elim (h.2 t a u.1)
      · exact a
      exact False.elim (u.2 _ a h.1)
    cases b
    · rfl
    rw [if_pos rfl] at e;omega
  rintro rfl
  exact ⟨_,h,p⟩

end Rule30.TrackSpool.Line
