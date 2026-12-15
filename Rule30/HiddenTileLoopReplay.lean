import Rule30.HiddenTileLoopPreview

/-! The finite representatives include the post-intervention
light cones too. No recurrence search is needed for a replay. -/
namespace Rule30.HiddenTile.Loop

variable {s : Program} {k n : Nat}

theorem agrees (lt : k<n) (eq : atStep s n=atStep s k) (b : Bool) (m t : Nat) (i : Int)
    (l : edge m≤i-↑t) :
    run (preview s m b) t i=run ((code s n).row [b]) t i := by
  rw [encoded lt eq,cone _ _ _ _ _ l]

theorem diagnostic (lt : k<n) (eq : atStep s n=atStep s k) (b : Bool)
    (m a t : Nat) (i : Int) (l : edge m≤i-↑t-↑(probe a)) :
    run (clear (preview s m b) a) t i=run (clear ((code s n).row [b]) a) t i := by
  apply light_cone
  intro j h _
  rw [clear,clear,Register.set,Register.set,agrees lt eq _ _ _ _ (by omega)]

theorem memoryPreview (b : Bool) (m i : Nat) (l : i<m) :
    run (preview hold m b) (probe i) (site i)=b ∧
    run (preview hold m b) (probe i+48) (site i-17)=b := by
  have z := samples hold b m i l
  dsimp only at z
  rw [stays,stays,show (hold i).data=false by rfl,Bool.or_false] at z
  exact z

theorem writtenPreview (b : Bool) (m i u : Nat) (l : i+u+1<m) :
    run (clear (preview hold m b) i) (48+830*u) (site (i+u)-17)=false ∧
    run (clear (preview hold m b) i) (830*(u+1)) (site (i+1+u))=false := by
  rw [diagnostic (s:=hold) (k:=0) (n:=1) (by decide) rfl _ _ _ _ _
      (by unfold edge site port probe;omega),
    diagnostic (s:=hold) (k:=0) (n:=1) (by decide) rfl _ _ _ _ _
      (by unfold edge site port probe;omega)]
  exact written b i u

end Rule30.HiddenTile.Loop
