import Rule30.DoubleRelayMealyRun

/-! A single generated pin can redirect the complete suffix of reports.
The preceding column may include the intervention in its recent history. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Mealy
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def change (p : Program) (x : State) (i : Nat) :=
  Relay.splice (input p x) (Serial.writeTime (3*i))

def join (s r : Nat → State) (i n : Nat) := if n<i then s n else r n

variable {p : Program} {s r : Nat → State} {i : Nat} {c : Bool}

theorem redirected (a : Execution p s) (b : Execution p r) (e : s i=pending c)
    (u : r i=pending (!c)) :
    Flow.Path (command p) (3*i) (flip (run (input p (s 0)) (Serial.writeTime (3*i))))
      (fun j => data p r (3*i+j)) := by
  apply Flow.Gate.path
  · have g := a.written i
    rw [e] at g
    rw [Nat.add_zero,(triple p r i).1,u]
    exact g.switch
  exact fun n => b.next (3*i+n)

theorem changed (a : Execution p s) (b : Execution p r) (e : s i=pending c)
    (u : r i=pending (!c)) :
    FiveRead.View (FiveRead.read (change p (s 0) i)) (data p (join s r i)) := by
  have h := (FiveRead.edited a.path (redirected a b e u)).view
  have v : (fun j => if j<3*i then data p s j else data p r (3*i+(j-3*i)))=
      data p (join s r i) := by
    funext j
    dsimp only
    by_cases l : j<3*i
    · simp only [if_pos l,data,join,if_pos (by omega : j/3<i)]
    simp only [if_neg l,Nat.add_sub_of_le (by omega : 3*i≤j),data,join,
      if_neg (by omega : ¬ j/3<i)]
  rwa [v] at h

theorem changedEvents (a : Execution p s) (b : Execution p r) (e : s i=pending c)
    (u : r i=pending (!c)) (q : Bool) (t : Nat) :
    report q (FiveRead.read (change p (s 0) i)) t ↔
      ∃ j,t=date j ∧ (p j).emit (if j<i then s j else r j)=q := by
  apply events (changed a b e u)
  intro j;unfold join;split
  · exact a.alive _
  exact b.alive _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Mealy
