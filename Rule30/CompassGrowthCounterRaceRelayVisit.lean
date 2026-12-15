import Rule30.CompassGrowthCounterRaceRelayStation

/-!
Local instruction boundaries. These lemmas require the two
actual station samples for the initial down and credit visits.
All later visits use just the presence of a returning walker.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open Cancel.Feedback.Cascade.Division.Store.Sum

def draining (i : Nat) : Teams := ⟨Chase.dock,Walk.drainAt i⟩
def writing (i : Nat) : Teams := ⟨Chase.dock,Walk.writeAt i⟩
def checking (y i : Nat) : Teams := ⟨Walk.readAt y i,Walk.drainAt i⟩
def giving (y i : Nat) : Teams := ⟨Walk.giveAt y i,Walk.writeAt i⟩

def Follows (p : Int) (pc : Label) (a : Teams) (z : Row)
    (pc' : Label) (a' : Teams) (k : Nat) : Prop :=
  ∃ r : Act,issue p pc a z=⟨pc',r,k⟩ ∧ arrive a ⟨pc',r,k⟩=a'

variable {pc pc' : Label} {a a' : Teams} {p : Int} {z : Row} {k y i : Nat}

theorem Follows.actual (h : Follows p pc a z pc' a' k) :
    watch p (mark pc a) z k=mark pc' a' := by
  obtain ⟨_,e,r⟩ := h
  rw [←r]
  exact arrival e

theorem Follows.timing (h : Follows p pc a z pc' a' k) :
    0<k ∧ k≤11 ∧ ∀ u,0<u → u<k → (watch p (mark pc a) z u).wait.val≠0 := by
  obtain ⟨_,e,_⟩ := h
  have f := bounded p pc a z
  rw [e] at f
  refine ⟨f.1,f.2,?_⟩
  intro u l b
  rw [depart e l (Nat.le_of_lt b)]
  dsimp [pending]
  omega

theorem drain_read (i : Nat) (h : z p=false) :
    Follows p .down (draining i) z .credit (writing i) 1 := by
  refine ⟨.none,by simp [issue,route,h],?_⟩
  dsimp [arrive,applyAct,move,draining,writing]
  rw [Chase.quiet,Walk.writing]

theorem drain_write (i : Nat) (h : z (p+1)=true) :
    Follows p .credit (writing i) z .down (draining (i+1)) 10 := by
  refine ⟨.kick,by simp [issue,route,h],?_⟩
  dsimp [arrive,applyAct,move,draining,writing]
  rw [Chase.quiet,Walk.credited]

theorem drain_zero (y : Nat) (h : z p=true) :
    Follows p .down (draining y) z (.back (decision 0)) (checking y 0) 1 := by
  refine ⟨.swap,by rw [issue,route,h];rfl,?_⟩
  dsimp [arrive,applyAct,move,draining,checking]
  rw [Chase.quiet,Walk.prepared]
  rfl

theorem back_read (p : Int) (s : Phase) (z : Row) (h : i<y) :
    Follows p (.back s) (checking y i) z (.give s) (giving y i) 1 := by
  refine ⟨.send,?_,?_⟩
  · dsimp only [issue,route,checking]
    rw [Walk.sees (by omega),decide_eq_false (by omega)]
    rfl
  dsimp [arrive,applyAct,move,checking,giving]
  rw [Walk.send h,Walk.writing]

theorem back_write (p : Int) (s : Phase) (z : Row) (y i : Nat) :
    Follows p (.give s) (giving y i) z (.back (flip s)) (checking y (i+1)) 10 := by
  refine ⟨.kick,rfl,?_⟩
  dsimp [arrive,applyAct,move,checking,giving]
  rw [Walk.giving,Walk.credited]

theorem back_zero (p : Int) (s : Phase) (z : Row) (y : Nat) :
    Follows p (.back s) (checking y y) z (exit s) (writing y) 1 := by
  refine ⟨.clear,?_,?_⟩
  · dsimp only [issue,route,checking]
    rw [Walk.sees (by omega),decide_eq_true rfl]
    rfl
  dsimp [arrive,applyAct,move,checking,writing]
  rw [Walk.reset,Chase.quiet,Walk.writing]

theorem increase (p : Int) (d : Bool) (z : Row) (y : Nat) :
    Follows p (.bonus d) (writing y) z (.back (.move (!d))) (checking (y+1) 0) 11 := by
  refine ⟨.grow,rfl,?_⟩
  dsimp [arrive,applyAct,move,writing,checking]
  rw [Walk.bonus,Chase.quiet]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
