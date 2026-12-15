import Rule30.WatchHeadCanalReturn

/-! One finite interval on a single row at any distance can force
the first loss of a stationary heartbeat. East of that interval
the rest of the computation is unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Return
open Watched.Control.Seven.Edge.Sound

variable {x : Row} {t n : Nat}

theorem signal (a : Port.Armed x) (q : Quiet x t) (s : Ready (run x t) n) :
    Break x (t+129*n+1) ∧
    ∃j, Port.test j+7=t+129*n ∧ Port.Clear x j ∧ Port.sample x j=false := by
  obtain ⟨f,_,p⟩ := passage a.1 q s
  have hit := (atZero _).mpr f.1
  have l : 14≤t+129*n := Nat.le_of_not_lt (fun e => a.2 _ e hit)
  have g := failure a.1 ⟨hit,fun i d => mt (atZero _).mp (f.2 i d)⟩ p (by omega)
  let j := (t+129*n-24)/13
  have e : Port.test j+7=t+129*n := by unfold Port.test j;omega
  refine ⟨g,j,e,?_⟩
  apply Port.necessary a
  rw [show Port.test j+8=t+129*n+1 by omega]
  exact g

/-- Never need to look at the past to obtain the upper bound. -/
theorem byDate (a : Port.Armed x) (s : Ready (run x t) n) :
    ∃d≤t+129*n+1,Break x d := by
  by_cases q : Quiet x t
  · exact ⟨_,Nat.le_refl _,(signal a q s).1⟩
  have p : ∃j,Port.sample x j=false := by
    apply Classical.byContradiction
    intro g
    apply q
    have e := (Port.silent a (fun i => by cases z : Port.sample x i with | false => exact False.elim (g ⟨i,z⟩) | true => rfl)).2
    exact fun i _ h => e ⟨i,h⟩
  obtain ⟨j,k,u⟩ := Port.earliest x p
  have f := Port.departure a k u
  have lt : Port.test j+7<t :=
    Nat.lt_of_not_ge (fun r => q (fun i l => f.1.2 i (by omega)))
  exact ⟨_,by show Port.test j+8≤_;omega,f.2⟩


theorem never (a : Port.Armed x) (g : Rings x) (t n : Nat) : ¬Ready (run x t) n := by
  intro s
  obtain ⟨_,_,b⟩ := byDate a s
  exact g.safe.2 b.failed

/-- If two in-flight packets qualify they agree on the arrival date.
This is an equality about the physical trajectory, independent of any
external reader's labelling of its commands. -/
theorem unique {u m : Nat} (a : Port.Armed x) (q : Quiet x t) (r : Quiet x u)
    (s : Ready (run x t) n) (w : Ready (run x u) m) : t+129*n=u+129*m := by
  have y := (signal a q s).1.first
  have z := (signal a r w).1.first
  rcases Nat.lt_trichotomy (t+129*n) (u+129*m) with l|e|l
  · exact False.elim (z.2 _ (by omega) y.1)
  · exact e
  exact False.elim (y.2 _ (by omega) z.1)

/-- At equal launch phase only station indices differing by a multiple
of thirteen can carry intact packets toward the same stationary phase. -/
theorem spacing {u m : Nat} {y : Row} (l : Lower x 0 t) (g : Lower y 0 u)
    (s : Road x n) (w : Road y m) : t%13=u%13 ↔ n%13=m%13 := by
  rw [matched l s,matched g w]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Return
