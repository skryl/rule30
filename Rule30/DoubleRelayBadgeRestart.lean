import Rule30.DoubleRelayBadgePeriodic

/-! Use the recurring controller at any matching phase. The edited path
can restart a state which the reference run lost long ago. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable {p : Mealy.Program} {s r : Nat → State} {k : Nat} {v : Bool}

def Same (p : Mealy.Program) (k : Nat) := ∀ i,p (k+i)=p i

theorem Same.packet (h : Same p k) (j : Nat) : command p (3*k+j)=command p j := by
  simp only [command,show (3*k+j)/3=k+j/3 by omega,show (3*k+j)%3=j%3 by omega,
    h _,Nat.add_assoc k,h _]

theorem restart (a : Execution p s) (b : Execution p r) (same : Same p k)
    (x : s k=pending v) (y : r 0=pending (!v)) :
    Flow.Path (command p) (3*k) (flip (run (input p (s 0)) (Serial.writeTime (3*k)))) (data p r) := by
  apply Flow.Gate.path
  · have g := a.written k
    rw [x,code,pendingAt] at g
    have e : data p r 0=pending (!v) := by
      change code p 0 (r 0)=_
      rw [y,code,pendingAt]
    rw [e];exact g.switch
  intro j;rw [same.packet,b.next]

def spliceState (s r : Nat → State) (k i : Nat) := if i<k then s i else r (i-k)

theorem restartView (a : Execution p s) (b : Execution p r) (same : Same p k)
    (x : s k=pending v) (y : r 0=pending (!v)) :
    FiveRead.View (FiveRead.read (change p (s 0) k)) (data p (spliceState s r k)) := by
  have h := (FiveRead.edited a.path (restart a b same x y)).view
  have w : (fun j => if j<3*k then data p s j else data p r (j-3*k))=
      data p (spliceState s r k) := by
    funext j
    by_cases l : j<3*k
    · simp only [if_pos l,data,spliceState,if_pos (by omega : j/3<k)]
    have e : p (j/3)=p (j/3-k) := by
      have e := same (j/3-k)
      rwa [Nat.add_sub_of_le (by omega)] at e
    simp only [if_neg l,data,spliceState,if_neg (by omega : ¬j/3<k),third,code,
      show (j-3*k)%3=j%3 by omega,show (j-3*k)/3=j/3-k by omega,e]
  rwa [w] at h

theorem restartEvents (a : Execution p s) (b : Execution p r) (same : Same p k)
    (x : s k=pending v) (y : r 0=pending (!v)) (q : Option Bool) (t : Nat) :
    report q (FiveRead.read (change p (s 0) k)) t ↔
      ∃ i,t=Mealy.date i ∧
        (if i<k then value (p i).emit (s i) else value (p (i-k)).emit (r (i-k)))=q := by
  rw [events (restartView a b same x y)]
  apply exists_congr
  intro i
  by_cases l : i<k
  · simp [l,spliceState]
  have e := same (i-k)
  rw [Nat.add_sub_of_le (by omega : k≤i)] at e
  rw [spliceState,if_neg l,if_neg l,e]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
