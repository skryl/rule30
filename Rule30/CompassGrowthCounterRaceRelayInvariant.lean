import Rule30.CompassGrowthCounterRaceRelayVisit

/-!
The local observer and the stationary alarm share one
instruction invariant. Every leg after the parity return is
allowed an arbitrary, eternally silent, row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open ForwardLoom.Scale (detector)

def epoch (y i : Nat) := 11*y+1+11*i
def finish (y : Nat) := 22*y+2

inductive Leg : Int → Phase → Nat → Nat → Row → Prop
  | test {m n i : Nat} {b : Bool} (h : n≤m) (l : i≤amount n b) :
      Leg (port m n) (decision i) (amount n b) i
        (run (physical m n b) (epoch (amount n b) i))
  | grow {p : Int} {d : Bool} {y i : Nat} {z : Row}
      (l : i≤y) (q : ¬detector.eventually z) : Leg p (.move d) y i z

inductive At : Int → State → Teams → Row → Prop
  | down {m n i : Nat} {b : Bool} (h : n≤m) (l : i≤amount n b) :
      At (port m n) (down (amount n b) i) (draining i) (run (physical m n b) (11*i))
  | credit {m n i : Nat} {b : Bool} (h : n≤m) (l : i<amount n b) :
      At (port m n) (creditAt (amount n b) i) (writing i) (run (physical m n b) (11*i+1))
  | back {p : Int} {s : Phase} {y i : Nat} {z : Row} (a : Leg p s y i z) :
      At p (back s y i) (checking y i) z
  | give {p : Int} {s : Phase} {y i : Nat} {z : Row} (a : Leg p s y i z) (l : i<y) :
      At p (give s y i) (giving y i) (run z 1)
  | bonus {p : Int} {d : Bool} {y : Nat} {z : Row} (q : ¬detector.eventually z) :
      At p (bonus d y) (writing y) z
  | stop {p : Int} {y : Nat} {z : Row} (q : detector.eventually z) : At p (stop y) (writing y) z

def Advances (p : Int) (c : State) (a : Teams) (z : Row) : Prop :=
  ∃ (k : Nat) (a' : Teams),Follows p c.pc a z (single c).pc a' k ∧
    At p (single c) a' (run z k) ∧ ∀ u<k,¬detector.fires (run z u)

variable {m n y i t : Nat} {b : Bool} {p : Int} {z : Row} {s : Phase}

theorem later (a : ¬detector.eventually z) (k : Nat) :
    ¬detector.eventually (run z k) := by
  rintro ⟨u,h⟩
  exact a ⟨k+u,by rw [run_add];exact h⟩

theorem quiet (h : n≤m) (l : t≤finish (amount n b)) :
    ¬detector.fires (run (physical m n b) t) := by
  have g := deadline h (amount n b) (by cases b <;> simp [amount])
  rw [Relay.exact _ _ _ h]
  unfold finish at l
  omega

theorem Leg.bound (a : Leg p s y i z) : i≤y := by cases a <;> assumption

theorem epoch_next (y i : Nat) : epoch y i+11=epoch y (i+1) := by unfold epoch;omega

theorem Leg.next (a : Leg p s y i z) (l : i<y) :
    Leg p (flip s) y (i+1) (run z 11) := by
  cases a with
  | test h g =>
    rw [←run_add,turn,epoch_next]
    exact .test h (by omega)
  | grow g f => exact .grow (by omega) (later f _)

theorem Leg.silent (a : Leg p s y i z) (l : 11*i+t≤11*y) :
    ¬detector.fires (run z t) := by
  cases a with
  | test h g =>
    rw [←run_add]
    exact quiet h (by unfold finish epoch;omega)
  | grow g f => exact fun q => f ⟨t,q⟩

theorem trigger (h : n≤m) :
    detector.eventually (run (physical m n true) (finish (amount n true))) := by
  have g := deadline h (amount n true) (by simp [amount])
  refine ⟨report m-finish (amount n true),?_⟩
  rw [←run_add,Nat.add_sub_of_le (by unfold finish;omega),Relay.exact _ _ _ h]
  exact ⟨rfl,rfl⟩

theorem forever (h : n≤m) : ¬detector.eventually (physical m n false) := by
  rintro ⟨t,f⟩
  have := ((Relay.exact _ _ _ h t).mp f).2
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
