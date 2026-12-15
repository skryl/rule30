import Rule30.MotorSearchPort

/-!
A list of instructions is searched in order. At the first occupied pair
the answer is the XOR of that pair. An empty list has answer zero.
The verification data below are used in the proof, never by the station.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
open Signal (heard)

def answer : List Pair → Bool
  | [] => false
  | p::ps => if occupied p then unequal p else answer ps

/-- Exact live passes up to a turn or an invariant escape. -/
def conclude (w : Nat) : Nat → Option Bool
  | 0 => if trigger w then some true else if w%4=2 then some false else none
  | n+1 => if trigger w then none else conclude (advance w) n

/-- A sufficient condition for a physical scan. Each advance must
restore the controller at least once on the same uninterrupted orbit.
The last 00 can end by escaping into a silent class. -/
inductive Reads : Nat → List Pair → Prop where
  | last {x d : Nat} {p : Pair} {ps : List Pair}
      (align : Aligned x p) (endOfScan : occupied p=true ∨ ps=[])
      (done : conclude (load x) d=some (unequal p)) :
      Reads x (p::ps)
  | more {x k : Nat} {p : Pair} {ps : List Pair}
      (align : Aligned x p) (blank : occupied p=false)
      (positive : 0<k) (travel : runs x k) (next : Reads (state x k) ps) :
      Reads x (p::ps)

variable {w x n : Nat} {v : Bool} {j : Int} {ps : List Pair} {p : Pair}

theorem concluded (h : conclude w n=some v) :
    live w n ∧ trigger (word w n)=v ∧ (v=false → word w n%4=2) := by
  induction n generalizing w with
  | zero =>
    refine ⟨by intro k hk;omega,?_⟩
    change trigger w=v ∧ (v=false → w%4=2)
    cases e : trigger w
    · simp [conclude,e] at h
      exact ⟨h.2.symm,fun _ => h.1⟩
    · simp [conclude,e] at h
      simp [h]
  | succ n ih =>
    cases e : trigger w
    · rw [conclude,e] at h
      obtain ⟨l,r⟩ := ih h
      refine ⟨?_,r⟩
      intro k hk
      cases k with
      | zero =>
        change ¬trigger w=true
        rw [e];decide
      | succ k => exact l k (by omega)
    · simp [conclude,e] at h

private theorem after {z : Row} (r : Ready z j w) (far : 19≤j) (l : live w n) :
    heard z ↔ heard (run z (11*n)) := by
  constructor
  · rintro ⟨t,hit⟩
    have bound := Signal.afterDecision r far l hit
    refine ⟨t-11*n,(Signal.delay _ _).mp ?_⟩
    rw [show 11*n+(t-11*n)=t by omega]
    exact hit
  rintro ⟨t,hit⟩
  exact ⟨11*n+t,(Signal.delay _ _).mpr hit⟩

theorem skip (far : 19≤j) (h : runs x n) :
    heard (start j x) ↔ heard (start (j+2*↑n) (state x n)) := by
  have q := after (prepared j _) far (schedule h).2
  rw [show 11*(2*n)=22*n by omega,←start,(orbit far h).1] at q
  exact q

theorem signal (far : 19≤j) (h : conclude (load x) n=some v) :
    heard (start j x) ↔ v=true := by
  obtain ⟨l,b,off⟩ := concluded h
  have r := prepared j (load x)
  have s := (r.passes far l).1
  rw [start,after r far l,Signal.exactSignal s (by omega)]
  constructor
  · intro yes
    cases e : v with
    | true => rfl
    | false => exact False.elim (escape (off e) yes)
  exact fun e => ⟨0,b.trans e⟩

theorem Reads.aligned (h : Reads x (p::ps)) : Aligned x p := by
  cases h with
  | last a _ _ => exact a
  | more a _ _ _ _ => exact a

theorem Reads.correct (h : Reads x ps) (far : 19≤j) :
    heard (start j x) ↔ answer ps=true := by
  induction h generalizing j with
  | @last x d p ps a e done =>
    rw [signal far done, answer]
    rcases e with on|rfl
    · rw [if_pos on]
    rcases p with ⟨b,c⟩
    cases b <;> cases c <;> decide
  | more _ blank _ travel _ ih =>
    rw [skip far travel,ih (by omega),answer,blank]
    rfl

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
