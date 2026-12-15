import Rule30.CompassGrowthCounterRaceCancelScan

/-!
A successful collision supplies the same cursor response as the
ordinary growth marker. The response depends on a single raw
triple and the next physical row at each visited instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Stop (detector)
open Beacon (Task PinsAt test write)

def Visit (s : Task) (y : Row) :=
  ∃ z t, stable z ∧ (3+t)%11=Beacon.phase s.fast ∧ y=run z t

namespace Visit
variable {s : Task} {y : Row} (h : Visit s y)
include h

theorem quiet : ¬detector.eventually y := by
  obtain ⟨z,t,a,_,rfl⟩ := h
  rintro ⟨u,e⟩
  exact Cancel.quiet a ⟨t+u,by rw [run_add];exact e⟩

theorem scans (d : Nat) :
    let j := Beacon.probe 0 d
    PinsAt y s.fast j ∧ test y s.fast j=decide (d=0) ∧
      write y s.fast j=if d=0 then !s.fast else s.fast := by
  obtain ⟨z,t,a,g,rfl⟩ := h
  exact scan a g d

theorem decided :
    let c := Beacon.cursor 0 s
    test y c.fast c.active=decide (s.sender=0 ∧ s.pay=.test) ∧
      step y (Beacon.out c.fast c.active)=s.onward.fast := by
  obtain ⟨_,a,b⟩ := h.scans s.remaining
  simp only [s.done] at a
  refine ⟨a,?_⟩
  change write y s.fast (Beacon.probe 0 s.remaining)=_
  rw [b,Task.onward]
  split
  · rfl
  rw [Task.ordinary];split <;> rfl

theorem response :
    (Beacon.cursor 0 s).sample 0 y (step y)=(Beacon.lag 0 s,Beacon.cursor 0 s.onward) := by
  obtain ⟨_,a,b⟩ := h.scans s.remaining
  rw [Beacon.Cursor.sample]
  dsimp only [Beacon.cursor]
  rw [a,show step y (Beacon.out s.fast (Beacon.probe 0 s.remaining))=_ from b,Beacon.lag,Task.onward]
  by_cases g : s.remaining=0
  · rw [if_pos (decide_eq_true g),if_pos g,if_pos g,if_pos g]
    exact congrArg (Prod.mk _) (Beacon.turned 0 s _)
  rw [if_neg (by simpa using g : ¬decide (s.remaining=0)=true),
    if_neg g,if_neg g,if_neg g]
  exact congrArg (Prod.mk _) (Beacon.advanced 0 s g)

theorem next : Visit s.onward (run y (Beacon.lag 0 s)) := by
  obtain ⟨z,t,a,l,rfl⟩ := h
  exact ⟨z,t+Beacon.lag 0 s,a,by rw [←Nat.add_assoc];exact Beacon.alignment 0 s l,(run_add _ _ _).symm⟩


end Visit

theorem enter (x : Nat) :
    Visit (Beacon.small 1) (run (seed x x) (meet x+2)) :=
  ⟨observed x x x,2,caught x,rfl,run_add _ _ _⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
