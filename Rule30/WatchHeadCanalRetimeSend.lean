import Rule30.WatchHeadCanalRetimeFlow

/-! The output is again a 16-cell packet at its first 01.
The common 129-tick frame ends in a state accepted by the next gate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime

def Sends (y : Nat → Row) (b : Int) (g : Gate) (a : Bool) :=
  let k := due (out g a)
  (∀i<k,¬hit (y i) b ∧ sees (y i) b g a i) ∧ Pulse (y k) b ∧
    Ready (y 129) b (out g a) ∧
    (∀j : Nat,∀i<129,¬hit (y i) (b-41*↑(j+1:Nat)))

variable {y : Nat → Row} {b d : Int} {a : Bool} {g : Gate}

theorem range (a : Bool) : 116≤due a ∧ due a≤129 ∧ (12+due a)%13=11 :=
  by cases a <;> decide

theorem Ready.send (q : Ready (y 0) d a) (f : follows y (d-41) g) :
    Sends y (d-41) g a := by
  obtain ⟨c,w⟩ := checked g a
  obtain ⟨r,l,s⟩ := range (out g a)
  have v := verify f q.1 q.2 c (by omega)
  rw [Nat.zero_add,w] at v
  have p : Pulse (y (due (out g a))) (d-41) := ⟨v.2.1.phase s,v.2.2⟩
  refine ⟨fun i hi => (v.1 i (Nat.zero_le i) hi).2,p,?_,?_⟩
  · cases e : out g a
    · rw [e] at p
      change Pulse (y 116) _ at p
      rw [show 129=116+13 by decide,finish f _ (by decide) _ (by decide)]
      exact aged p
    rw [e] at p
    exact fresh p
  intro j i hi
  by_cases l : i<due (out g a)
  · exact (v.1 i (Nat.zero_le i) l).1.far j
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [finish f _ (by omega) _ (by omega),
    show d-41-41*↑(j+1:Nat)=d-41-41-41*↑j by omega]
  exact p.transfer.1.dark _ _ (by omega)

theorem Sends.wire (h : Sends y b .wire a) :
    y 3 (b+35)=a ∧ y 27 (b+24)=(!a) := by
  have l := (range (out .wire a)).1
  constructor
  · simpa [sees,probe,Int.add_assoc] using (h.1 3 (by omega)).2
  simpa [sees,probe,Int.add_assoc] using (h.1 27 (by omega)).2

theorem Sends.early (h : Sends y b .early a) : y 3 (b+35)=a := by
  simpa [sees,probe,Int.add_assoc] using (h.1 3 (by simp [due,out])).2

theorem Sends.late (h : Sends y b .late a) : y 27 (b+24)=(!a) := by
  simpa [sees,probe,Int.add_assoc] using (h.1 27 (by simp [due,out])).2

theorem Sends.invert (h : Sends y b .invert a) :
    y 0 (b+30)=true ∧ y 3 (b+28)=true := by
  have l := (range (out .invert a)).1
  constructor
  · simpa [sees,probe,Int.add_assoc] using (h.1 0 (by omega)).2
  simpa [sees,probe,Int.add_assoc] using (h.1 3 (by omega)).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
