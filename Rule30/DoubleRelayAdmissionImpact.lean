import Rule30.DoubleRelayAdmissionEdit

/-!
After one selected crossing the untouched older suffix is still
ahead of all retained writes. The fixed detector then gives exactly
the alternate ordered payload, followed by its own endless cycle.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
open Serial (writeTime seenTime returnTime)

variable {d : Word} {j : Nat}

theorem nextEntry (k : Nat) (b : Bool) (l : j<d.length) :
    let n := index d (4*k) (entry (j+1))
    let oldRow := run (input d both) (writeTime n)
    let newRow := edited d k j b (writeTime n)
    Gate d n oldRow (pack both) ∧ Gate d n newRow (pack (removed b)) ∧
    (here d both (4*k) (j+1+2)).tape=
      (old d (4*k)).drop (j+1)++(true::waiting both) ∧
    (here d (removed b) (4*k) (j+1+2)).tape=
      (old d (4*k)).drop (j+1)++(true::waiting (removed b)) := by
  let n := index d (4*k) (entry (j+1))
  have e (z : Bits) : result d z n=pack z := by
    unfold n
    rw [atTime _ _ _ _ (by unfold entry turns;omega),seeded,
      atEntry _ _ _ (by rw [old_length];omega)]
  have v : branch d k j b n=removed b := by
    rw [branch,if_neg (by unfold n point cross entry index;cases b <;> simp <;> omega)]
  have a := written d both n
  have u := back k b l n
  rw [e] at a
  rw [v,e] at u
  exact ⟨a,u,by rw [preserved _ _ _ _ (by omega),seeded],
    by rw [preserved _ _ _ _ (by omega),seeded]⟩

theorem atMoment (k : Nat) (b : Bool) (l : j<d.length) (r i : Nat) (u : i<6) :
    branch d k j b (marker d r i)=if r<4*k then both else removed b := by
  have v : point d k j b=index d (4*k) (entry j+(if b then 3 else 2)) := rfl
  rw [branch,v,marker]
  by_cases h : r<4*k
  · have e := Nat.mul_le_mul_left (turns d.length) (show r+1≤4*k by omega)
    rw [Nat.mul_succ] at e
    rw [if_pos h,if_pos (by unfold index begin entry;unfold turns at *;omega)]
  have e := Nat.mul_le_mul_left (turns d.length) (show 4*k≤r by omega)
  rw [if_neg h,if_neg (by unfold index begin entry;cases b <;> simp <;> omega)]

theorem detectAfter (k : Nat) (b : Bool) (l : j<d.length) (t : Nat) :
    signal.fires (edited d k j b t) ↔
      ∃ r i, i<6 ∧ t=seenTime (marker d r i) ∧
        spin (if r<4*k then both else removed b) r=target i := by
  rw [signal,eventsAfter k b l]
  constructor
  · rintro ⟨n,e,v⟩
    obtain ⟨r,i,u,rfl,g⟩ := (occurrence _ _ _).mp v
    rw [atMoment _ _ l r i u] at g
    exact ⟨r,i,u,e,g⟩
  rintro ⟨r,i,u,e,v⟩
  refine ⟨_,e,(occurrence _ _ _).mpr ⟨r,i,u,rfl,?_⟩⟩
  rwa [atMoment _ _ l r i u]

theorem changedSignal (k : Nat) (b : Bool) (l : j<d.length) (i : Nat) (u : i<6) :
    let t := seenTime (marker d (4*k) i)
    (signal.fires (run (input d both) t) ↔ i=3 ∨ i=5) ∧
    (signal.fires (edited d k j b t) ↔ if b then i=1 else i=2 ∨ i=4) := by
  have h := events d both 0 (seenTime (marker d (4*k) i))
  have v := eventsAfter k b l 0 (seenTime (marker d (4*k) i))
  have e (f : Nat → Prop) :
      (∃ n,seenTime (marker d (4*k) i)=seenTime n ∧ f n) ↔ f (marker d (4*k) i) := by
    constructor
    · rintro ⟨n,g,a⟩
      unfold seenTime at g
      rwa [show marker d (4*k) i=n by omega]
    exact fun a => ⟨_,rfl,a⟩
  rw [e,atMarker _ _ _ _ u,pulse,seeded,positions _ _ u] at h
  rw [e,atMoment _ _ l _ _ u,if_neg (by omega),atMarker _ _ _ _ u,pulse,seeded,
    positions _ _ u] at v
  dsimp only [signal]
  rw [h,v]
  cases b <;> simp [both,removed]

theorem affected (k : Nat) (b : Bool) (l : j<d.length) :
    let n := marker d (4*k) 3
    signal.fires (run (input d both) (seenTime n)) ∧
    ¬signal.fires (edited d k j b (seenTime n)) := by
  obtain ⟨g,v⟩ := changedSignal k b l 3 (by decide)
  exact ⟨g.mpr (.inl rfl),fun h => absurd (v.mp h) (by cases b <;> decide)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
