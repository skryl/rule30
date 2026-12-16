import Rule30.MovingReelFlip

/-! A one-cell diagnostic at the same physical location, anywhere
inside the retention interval, switches the unclocked report. All
subsequent rows use ordinary Rule 30. -/
namespace Rule30.MovingReel

def switched (a : Bool) (n k : Nat) : Row := fun i =>
  let x := run (exampleSeed a n) (contactTime k)
  if i= -47572 then !x i else x i

def switchedColumn (a : Bool) (n k : Nat) (t : Nat) :=
  if t<contactTime k then run (exampleSeed a n) t (-48520)
  else run (switched a n k) (t-contactTime k) (-48520)

theorem switched.view (a : Bool) (n k : Nat) :
    flipLow (contactRow a n k)=(fun i => switched a n k (i-47572)) := by
  funext i
  simp only [flipLow,contactRow.actual,switched,show i-47572= -47572 ↔ i=0 by omega]

theorem switched.trace (a : Bool) (n k : Nat) (l : 0<k) (u : k≤release n) :
    ∀ t,103081≤t → switchedColumn a n k t=run (exampleSeed (!a) n) t (-48520) := by
  intro t b
  rw [switchedColumn]
  split
  · exact exampleSeed.silent _ _ _ _ b (by unfold contactTime period at *;omega)
  have w := flipLow.trace a n k l u (t-contactTime k)
  rw [switched.view,Recurrent.translate,contactRow,←run_add,station.sensor,
    show 103081+(period*k+(t-contactTime k))=t by unfold contactTime at *;omega] at w
  exact w

theorem switched.alarm (a : Bool) (n k t : Nat) (l : 0<k) (u : k≤release n) :
    recognizes (switchedColumn a n k) t ↔ t=startMark n ∧ a=true := by
  rw [recognizes.same (switched.trace a n k l u)]
  cases a <;> simp

theorem switched.delayed (a : Bool) (before wait : Nat) (t : Nat) :
    let n := before+wait
    let k := 1+before
    let x := exampleSeed a n
    let y := switched a n k
    run x (contactTime k) (-47572)=a ∧ y (-47572)=(!a) ∧
    (∀ i,i≠ -47572 → y i=run x (contactTime k) i) ∧
    startMark n=contactTime k+period*(7+wait)+1103 ∧
    (reports x t ↔ t=startMark n ∧ a=false) ∧
    (recognizes (switchedColumn a n k) t ↔ t=startMark n ∧ a=true) := by
  dsimp only
  have l : 1+before≤release (before+wait) := by unfold release;omega
  have h := (contactRow.storage a (before+wait) (1+before) (by omega) l).1
  refine ⟨h,?_,?_,?_,exampleSeed.signal _ _ _,switched.alarm _ _ _ _ (by omega) l⟩
  · simp only [switched,if_true,h]
  · intro i e
    simp only [switched,if_neg e]
  unfold startMark moment contactTime period release
  omega

end Rule30.MovingReel
