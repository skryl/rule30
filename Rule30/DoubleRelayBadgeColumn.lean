import Rule30.DoubleRelayBadgeRun

/-! None denotes empty. Absence of a frame is separate from the three
possible reports inside a frame. Every tick, including initial loading,
is covered by a single fixed predicate. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def report (b : Option Bool) (f : Nat → Bool) (t : Nat) :=
  ∃ x,Mealy.frameWith read x b f t

variable {p : Mealy.Program} {s r : Nat → State} {i : Nat} {c : Bool}

theorem events {f : Nat → Bool} (h : FiveRead.View f (data p s)) (b : Option Bool) (t : Nat) :
    report b f t ↔ ∃ i,t=Mealy.date i ∧ value (p i).emit (s i)=b := by
  have a (x : State) := Mealy.framed (u:=fun j => code p j (s j))
    (v:=fun j => third p j (s j)) h (triple p s)
    (fun j => (correct (p j).emit (s j)).1) read x b t
  have e (j : Nat) : read (code p j (s j)) (third p j (s j))=value (p j).emit (s j) :=
    (correct _ _).2.2
  simp only [report,a,e]
  exact ⟨fun ⟨_,j,l,_,u⟩ => ⟨j,l,u⟩,fun ⟨j,l,u⟩ => ⟨_,j,l,rfl,u⟩⟩

def probe (p : Mealy.Program) (q : State) := FiveRead.read (run (input p q))

theorem Execution.events (h : Execution p s) (b : Option Bool) (t : Nat) :
    report b (probe p (s 0)) t ↔ ∃ i,t=Mealy.date i ∧ value (p i).emit (s i)=b :=
  Badge.events (FiveRead.track h.path).view b t

theorem Execution.stop (h : Execution p s) (t : Nat) :
    report none (probe p (s 0)) t ↔ ∃ i,t=Mealy.date i ∧ s i=0 := by
  simp [h.events,value]

def change (p : Mealy.Program) (x : State) (i : Nat) :=
  Relay.splice (input p x) (Serial.writeTime (3*i))

theorem redirected (a : Execution p s) (b : Execution p r) (e : s i=pending c)
    (u : r i=pending (!c)) :
    Flow.Path (command p) (3*i) (flip (run (input p (s 0)) (Serial.writeTime (3*i))))
      (fun j => data p r (3*i+j)) := by
  apply Flow.Gate.path
  · have g := a.written i
    rw [e,code,pendingAt] at g
    rw [Nat.add_zero,(triple p r i).1,u,code,pendingAt]
    exact g.switch
  exact fun n => b.next (3*i+n)

theorem changed (a : Execution p s) (b : Execution p r) (e : s i=pending c)
    (u : r i=pending (!c)) :
    FiveRead.View (FiveRead.read (change p (s 0) i)) (data p (Mealy.join s r i)) := by
  have h := (FiveRead.edited a.path (redirected a b e u)).view
  have v : (fun j => if j<3*i then data p s j else data p r (3*i+(j-3*i)))=
      data p (Mealy.join s r i) := by
    funext j
    dsimp only
    by_cases l : j<3*i
    · simp only [if_pos l,data,Mealy.join,if_pos (by omega : j/3<i)]
    simp only [if_neg l,Nat.add_sub_of_le (by omega : 3*i≤j),data,Mealy.join,
      if_neg (by omega : ¬ j/3<i)]
  rwa [v] at h

theorem changedEvents (a : Execution p s) (b : Execution p r) (e : s i=pending c)
    (u : r i=pending (!c)) (q : Option Bool) (t : Nat) :
    report q (FiveRead.read (change p (s 0) i)) t ↔
      ∃ j,t=Mealy.date j ∧ value (p j).emit (if j<i then s j else r j)=q :=
  events (changed a b e u) q t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
