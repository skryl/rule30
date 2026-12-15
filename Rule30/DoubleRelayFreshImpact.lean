import Rule30.DoubleRelayFreshEdit

/-!
The edited queue retains every older symbol and the unelected
stored digit. The two new heads then drive different appendants,
and change a stationary detector on that very round.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
open Serial (writeTime seenTime)

variable {s : Supply} {p : Nat}

theorem beforeData (s : Supply) (k p : Nat) (b : Bool) :
    point s k b p<held s (4*k) p := by
  cases p <;> cases b <;> simp [point,held,cross,index] <;> omega

theorem preserved (k : Nat) (b : Bool) (u : p≤s.later.length) :
    let n := held s (4*k) p
    let v := (old s (4*k)).drop p
    let x := run (input s both) (writeTime n)
    let y := edited s k p b (writeTime n)
    pins x=both ∧ pins y=removed b ∧
      (here s both (4*k) (p+4)).tape=v++[true,(pins x).1,(pins x).2] ∧
      (here s (removed b) (4*k) (p+4)).tape=v++[true,(pins y).1,(pins y).2] := by
  have h := written s both (held s (4*k) p)
  have e := back k b u (held s (4*k) p)
  rw [retained _ _ _ _ u,seeded] at h
  rw [branch,if_neg (Nat.not_lt.mpr (Nat.le_of_lt (beforeData _ _ _ _))),
    retained _ _ _ _ u,seeded] at e
  dsimp only
  rw [twoPins h,twoPins e]
  refine ⟨rfl,rfl,?_,?_⟩
  · simp only [here]
    rw [seeded,delayed _ _ _ _ u]
  simp only [here]
  rw [seeded,delayed _ _ _ _ u]

theorem consumed (k : Nat) (b : Bool) (u : p≤s.later.length) :
    let x := edited s k p b
    let a := x (writeTime (reuse s (4*k) 0)) (-301)
    let c := x (writeTime (reuse s (4*k) 1)) (-301)
    (a,c)=removed b ∧
      (here s (removed b) (4*k) (s.later.length+7)).tape=true::waiting (a,c) ∧
      (here s (removed b) (4*k) (s.later.length+8)).tape=payload (a,c) := by
  have e (i : Nat) : branch s k p b (reuse s (4*k) i)=removed b := by
    have h := beforeData s k p b
    rw [branch,if_neg (by unfold held index at h;unfold reuse index resume;omega)]
  have a := back k b u (reuse s (4*k) 0)
  have c := back k b u (reuse s (4*k) 1)
  rw [e,atReuse _ _ _ _ (by decide),seeded] at a c
  have f : pins (edited s k p b (writeTime (reuse s (4*k) 0)))=removed b := twoPins a
  have g : pins (edited s k p b (writeTime (reuse s (4*k) 1)))=swap (removed b) := twoPins c
  have v := congrArg Prod.fst f
  have w := congrArg Prod.fst g
  simp only [pins,swap] at v w
  dsimp only
  rw [v,w]
  refine ⟨rfl,?_,?_⟩
  · simp only [here]
    rw [seeded]
    exact (entrance (old s (4*k)) s.later (removed b) 2 (by decide)).1
  simp only [here]
  rw [seeded]
  exact (transfer (old s (4*k)) s.later (removed b) 0).1.trans (bodyStart _ _)

theorem atMoment (k : Nat) (b : Bool) (l : p≤s.later.length) (r i : Nat) (u : i<6) :
    branch s k p b (marker s r i)=if r<4*k then both else removed b := by
  have a : index s (4*k) 0≤point s k b p := by
    cases p <;> cases b <;> simp [point,cross,index]
  have v := beforeData s k p b
  rw [branch,marker]
  by_cases h : r<4*k
  · have e := Nat.mul_le_mul_left (turns s.later) (show r+1≤4*k by omega)
    rw [Nat.mul_succ] at e
    rw [if_pos h,if_pos (by unfold index at a;unfold index resume;unfold turns at *;omega)]
  have e := Nat.mul_le_mul_left (turns s.later) (show 4*k≤r by omega)
  rw [if_neg h,if_neg (by unfold held index at v;unfold index resume;omega)]

theorem detectAfter (k : Nat) (b : Bool) (u : p≤s.later.length) (t : Nat) :
    signal.fires (edited s k p b t) ↔
      ∃ r i,i<6 ∧ t=seenTime (marker s r i) ∧
        spin (if r<4*k then both else removed b) r=target i := by
  rw [signal,eventsAfter k b u]
  constructor
  · rintro ⟨n,e,v⟩
    obtain ⟨r,i,l,rfl,g⟩ := (occurrence _ _ _).mp v
    rw [atMoment _ _ u r i l] at g
    exact ⟨r,i,l,e,g⟩
  rintro ⟨r,i,l,e,v⟩
  refine ⟨_,e,(occurrence _ _ _).mpr ⟨r,i,l,rfl,?_⟩⟩
  rwa [atMoment _ _ u r i l]

theorem changedSignal (k : Nat) (b : Bool) (l : p≤s.later.length) (i : Nat) (u : i<6) :
    let t := seenTime (marker s (4*k) i)
    (signal.fires (run (input s both) t) ↔ i=3 ∨ i=5) ∧
    (signal.fires (edited s k p b t) ↔ if b then i=1 else i=2 ∨ i=4) := by
  have h := events s both 0 (seenTime (marker s (4*k) i))
  have v := eventsAfter k b l 0 (seenTime (marker s (4*k) i))
  have e (f : Nat → Prop) :
      (∃ n,seenTime (marker s (4*k) i)=seenTime n ∧ f n) ↔ f (marker s (4*k) i) := by
    constructor
    · rintro ⟨n,g,a⟩
      unfold seenTime at g
      rwa [show marker s (4*k) i=n by omega]
    exact fun a => ⟨_,rfl,a⟩
  rw [e,atMarker _ _ _ _ u,pulse,seeded,positions _ _ u] at h
  rw [e,atMoment _ _ l _ _ u,if_neg (by omega),atMarker _ _ _ _ u,pulse,seeded,
    positions _ _ u] at v
  dsimp only [signal]
  rw [h,v]
  cases b <;> simp [both,removed]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
