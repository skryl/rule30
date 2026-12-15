import Rule30.CompassGrowthCounterRaceBridgeOption

/-!
Verification of the alternate source history, including
the pre-launch X and Y tests and the earlier detector ticks.
The western repair is common to all hidden positive
remainders at one choice of X.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open Queue.Tower.Sentry.Canal
open ForwardLoom
open Scale (detector)

variable {m x y : Nat}

theorem compStage (h : x<y) :
    (∀j<Relay.point (budget m),run (companion m x y) (release m x) j=
      Balance.board Queue.Flare.Back.blank (Relay.tape (budget m)) (Relay.guards (budget m)) j)
    ∧ run (companion m x y) (release m x) (Relay.point (budget m))=true := by
  have g := (Relay.transit (v:=run (run (companion m x y) (launch x)))
    (prepared h) (Sluice.ordinary _ _ _)).2
  rw [←run_add,run,←port,loaded h] at g
  exact g

theorem compTrace (h : x<y) (l : x≤m) (t : Nat) :
    detector.fires (run (companion m x y) t) ↔ t=report m x := by
  have g := compStage (m:=m) h
  have z := Balance.keepBelow (Balance.ready ..) g.1
  by_cases q : t≤release m x
  · refine iff_of_false ?_ (by unfold report Relay.residual;omega)
    apply Escort.clear z.1.1 (far l) _ q
    rw [Scale.geometry,Scale.stop];omega
  have b := Relay.release z (t-release m x)
  rw [←run_add,Nat.add_sub_of_le (by omega),g.2] at b
  rw [b,report]
  simp only [and_true]
  omega

theorem compValid (h : x<y) (l : x≤m) :
    Valid (port m) x 0 (report m x) (companion m x y) := by
  have a := valid (Nat.le_of_lt h) l
  refine ⟨?_,?_,?_,by omega,a.late,?_⟩
  · intro i u
    by_cases e : i=x
    · subst i
      rw [decide_eq_false (by simp)]
      have q (j : Int) (b : port m-4≤j) (g : j<port m) :
          step (run (companion m x y) (turn x)) j=false := by
        change run (companion m x y) (launch x) j=false
        rw [same h (by omega)]
        exact blank (by omega) b g
      exact forced (q _ (by omega) (by omega)) (q _ (by omega) (by omega))
    have b := ((discrepancy m x y).after (turn i)).2
    rw [probe,b _ (by unfold ray launch turn;omega),b _ (by unfold ray launch turn;omega)]
    exact a.first i u
  · intro i u
    rw [((discrepancy m x y).after (turn i+1)).2 _ (by unfold ray launch turn;omega)]
    exact a.paid i u
  · intro i u
    rw [show i=0 by omega,decide_eq_true rfl]
    simpa [visit,site,launch] using loaded (m:=m) h
  intro t
  rw [compTrace h l]
  simp

theorem compWall (l : x≤m) : Queue.Flare.Base (companion m x y) (edge m) 47 := by
  have a := (compStage (m:=m) (Nat.lt_succ_self x)).1
  have f : Queue.Flare.Base (run (companion m x (x+1)) (release m x))
      (Balance.border (Relay.tape (budget m)) (Relay.guards (budget m)))
      (Balance.phase0 (Relay.tape (budget m)) (Relay.guards (budget m))) := by
    intro i hi
    have ip : i<Relay.point (budget m) := by
      have := (Relay.geometry (budget m)).1
      unfold Balance.border at hi
      omega
    rw [a i ip];exact Balance.base _ _ _ i hi
  have g : Queue.Flare.Base (companion m x (x+1)) (wallAt m x) (western m x) :=
    Queue.Flare.Back.past f
  intro i hi
  have k : i<port m := by
    have := (Relay.geometry (budget m)).1
    unfold edge wallAt Balance.border at hi
    unfold port Relay.port
    omega
  have e : companion m x y i=companion m x (x+1) i := by simp [companion,k]
  unfold edge at hi ⊢
  rw [e,g i (by unfold wallAt release launch turn at *;omega)]
  apply Queue.Flare.same
  unfold wallAt western release launch turn
  omega

theorem compEast (l : y≤m) (i : Int) (u : edge m+↑(width m)≤i) :
    companion m x y i=false := by
  rw [(discrepancy m x y).2 i (by unfold width at u;unfold ray;omega)]
  exact east l i u

def altPaint (w : Pulse.Word) : Sluice.Strip :=
  let u := Pulse.parse w
  let m := max u.1.length u.2.length
  ⟨companion m (u.1.count true) (u.2.count true),edge m,width m,
    compWall (Nat.le_trans List.count_le_length (Nat.le_max_left _ _)),
    compEast (Nat.le_trans List.count_le_length (Nat.le_max_right _ _))⟩

def altCode := Sluice.Strip.code altPaint

theorem altEncoded (a : x≤m) (b : y≤m) :
    altCode.row (input m x y)=companion m x y := by
  rw [altCode,Sluice.Strip.encoded]
  simp only [altPaint,input,Pulse.parsed,size a,size b,weight,Nat.max_self]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
