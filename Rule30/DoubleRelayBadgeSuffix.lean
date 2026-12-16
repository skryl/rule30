import Rule30.DoubleRelayBadgeContact

/-! Start an alternative computation at any matching program suffix.
Columns can straddle the change. No requirement is imposed on the
earlier register values of the alternative. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable {p : Mealy.Program} {s r : Nat → State} {k : Nat} {v : Bool}
def tail (p : Mealy.Program) (k i : Nat) := p (k+i)
def rest (s : Nat → State) (k i : Nat) := s (k+i)

theorem Execution.tail (a : Execution p s) (k : Nat) :
    Execution (Badge.tail p k) (rest s k) := by
  intro i;unfold Badge.tail rest;rw [a,Nat.add_assoc]

theorem later (p : Mealy.Program) (k j : Nat) :
    command p (3*k+j)=command (tail p k) j := by
  simp only [command,tail,show (3*k+j)/3=k+j/3 by omega,show (3*k+j)%3=j%3 by omega,Nat.add_assoc]

theorem pieces (p : Mealy.Program) (s r : Nat → State) (k j : Nat) :
    data p (spliceState s r k) j=
      if j<3*k then data p s j else data (tail p k) r (j-3*k) := by
  by_cases l : j<3*k
  · simp only [if_pos l,data,spliceState,if_pos (by omega : j/3<k)]
  simp only [if_neg l,data,spliceState,if_neg (by omega : ¬ j/3<k),third,code,
    show (j-3*k)%3=j%3 by omega,show (j-3*k)/3=j/3-k by omega,tail,
    Nat.add_sub_of_le (by omega : k≤j/3)]

theorem cut {a : Nat → Row} (h : Execution p s) (b : Execution (tail p k) r)
    (pre : ∀ t,t<6566*(3*k) → a t=run (input p (s 0)) t)
    (post : ∀ t,Serial.writeTime (3*k)≤t → a t=run (a (Serial.writeTime (3*k))) (t-Serial.writeTime (3*k)))
    (gate : Flow.Gate (command p) (3*k) (a (Serial.writeTime (3*k))) (code (tail p k) 0 (r 0))) :
    FiveRead.View (FiveRead.read a) (data p (spliceState s r k)) := by
  have w : Flow.Path (command p) (3*k) (a (Serial.writeTime (3*k))) (data (tail p k) r) := by
    apply Flow.Gate.path
    · exact gate
    intro j;rw [later,b.next]
  apply FiveRead.Emissions.view
  intro j
  rw [pieces]
  by_cases l : j<3*k
  · rw [if_pos l]
    obtain ⟨g,n,x,e,u⟩ := FiveRead.track h.path j
    refine ⟨g,n,x,e,?_⟩
    intro t lo hi
    rw [pre _ (by omega)]
    exact u _ lo hi
  rw [if_neg l]
  refine ⟨Flow.script (command p),3*k+(j-3*k)+1,_,w (j-3*k),?_⟩
  intro t lo hi
  rw [post _ (by unfold Serial.writeTime;omega),←run_add,
    show 6566*j+t-Serial.writeTime (3*k)=6566*(j-3*k)+(t-663) by unfold Serial.writeTime;omega]

theorem rawChange (h : Execution p s) (b : Execution (tail p k) r)
    (l : s k=occupied v) (u : r 0=occupied (!v)) :
    FiveRead.View (FiveRead.read (spliceAt (input p (s 0)) k)) (data p (spliceState s r k)) := by
  apply cut h b
  · intro t a;rw [spliceAt,if_pos (by unfold atStep tick;omega)]
  · intro t a
    rw [spliceAt,if_neg (by unfold atStep tick;unfold Serial.writeTime at a;omega),
      spliceAt,if_neg (by unfold atStep tick Serial.writeTime;omega),←run_add,
      show Serial.writeTime (3*k)-atStep k+(t-Serial.writeTime (3*k))=t-atStep k by
        unfold Serial.writeTime atStep tick;unfold Serial.writeTime at a;omega]
  rw [spliceAt,if_neg (by unfold atStep tick Serial.writeTime;omega),
    show Serial.writeTime (3*k)-atStep k=4 by unfold Serial.writeTime atStep tick;omega,
    u,code,tag]
  exact (trigger h l).2.2

theorem rawReports (h : Execution p s) (b : Execution (tail p k) r)
    (l : s k=occupied v) (u : r 0=occupied (!v)) (q : Option Bool) (t : Nat) :
    report q (FiveRead.read (spliceAt (input p (s 0)) k)) t ↔
      ∃ i,t=Mealy.date i ∧ value (p i).emit (spliceState s r k i)=q :=
  events (rawChange h b l u) q t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Badge
