import Rule30.ForwardLoomStrideSimulation

/-! The two branches share the full ordinary time coordinate.
Their upper strips differ only along the sampled moving tap.
At contact even the lower half-lines are identical. -/
namespace Rule30.SparseTag.Sync
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Duel (Layout)
open Duel (raw)

variable (m n : Nat) (b : Bool)

theorem calibrated : start m n b=(plan m n).direct
    (factor m n b*Rotor.Front.Pair.Compass.Queue.launch 0 (raw m n b)) := by
  rw [installed,Layout.matchesStart]
  exact (plan m n).identical b (aligned m n b) (placement m n b) (enough m n)

private theorem pulls {x y : Row} {t : Nat} {i r : Int}
    (bound : ∀ j>r,x j=y j)
    (e : Copy.flip (run x t) i=run y t) : Rightmost x y (i-↑t) := by
  have h : Rightmost (run x t) (run y t) i := by
    rw [←e]
    constructor
    · simp [Copy.flip]
    intro j hj
    rw [Copy.flip,if_neg (by omega)]
  have g : x≠y := by intro a;exact h.1 (congrFun (congrArg (fun z => run z t) a) i)
  obtain ⟨u,f⟩ := exists_rightmost g bound
  have a := (f.after t).unique h
  rw [show i-↑t=u by omega]
  exact f

theorem initialDifference :
    Rightmost (start m n b) (start m n (!b)) ((plan m n).tap-↑(ticks (Duel.size m n))) := by
  refine pulls (x:=start m n b) (y:=start m n (!b)) (t:=ticks (Duel.size m n))
    (i:=(plan m n).tap) (r:=(plan m n).left+↑(plan m n).width) ?_ (exchange m n b)
  intro j hj
  rw [installed,installed,Layout.blank _ _ _ (by omega),Layout.blank _ _ _ (by omega)]

theorem ray (t : Nat) :
    Rightmost (run (start m n b) t) (run (start m n (!b)) t)
      ((plan m n).tap-↑(ticks (Duel.size m n))+↑t) :=
  (initialDifference m n b).after t

theorem commonContact :
    (clock m n false).P*(Duel.plan m n false).age=
      (clock m n true).P*(Duel.plan m n true).age ∧
    Copy.flip (run (start m n false) (ticks (Duel.size m n))) (plan m n).tap=
      run (start m n true) (ticks (Duel.size m n)) :=
  ⟨(timing m n false).trans (timing m n true).symm,exchange m n false⟩

theorem differentRates : (clock m n false).P≠(clock m n true).P := by
  intro e
  have t := (commonContact m n).1
  rw [e] at t
  have a := Nat.eq_of_mul_eq_mul_left (clock m n true).positive t
  apply Duel.different m n false
  rw [Layout.ticks,Layout.ticks,a]
  rfl

theorem tie :
    first (start m m true) (signal m m) ∧
      ¬Rotor.Front.Pair.Compass.Queue.Flare.rings (changed m m true) ∧
      ¬Rotor.Front.Pair.Compass.Queue.Flare.rings (start m m false) ∧
      first (changed m m false) (lag m m) :=
  ⟨(result m m true).1 (.inr rfl),(trial m m true).2 (by simp),
    (result m m false).2 (by simp),(trial m m false).1 (.inr rfl)⟩

end Rule30.SparseTag.Sync
