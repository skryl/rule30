import Rule30.CompassGrowthCounterRaceRelayHistory

/-!
Protected two-counter transfer. Both legal rows agree off
one site at the same late DEC Y visit. Toggling that bit
switches the next instruction, the length of the following
X pass, the terminal parity and the complete stationary trace.
The odd run sustains unbounded transfers with four blind
walkers. No reset or further Rule 30 edits occur.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open ForwardLoom.Scale (detector)
open Queue.Tower.Sentry.Canal

def date (y : Nat) : Nat → Nat
  | 0 => finish y
  | j+1 => date y j+11+11*(y+j+1)+1

def direction : Nat → Bool
  | 0 => true
  | j+1 => !direction j

variable {p : Int} {z : Row} {y q t i m n : Nat} {b d : Bool}

theorem leg (v : Visit p z y t (back (.move d) q 0) (checking q 0)) (l : i≤q) :
    Visit p z y (t+11*i) (back (.move d) q i) (checking q i) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    rw [show t+11*(i+1)=t+11*i+11 by omega]
    exact nextPair (ih (by omega)) (by omega)

theorem growing (h : n≤m) (j : Nat) :
    Visit (port m n) (physical m n false) (amount n false) (date (amount n false) j)
      (bonus (direction j) (amount n false+j)) (writing (amount n false+j)) := by
  induction j with
  | zero => exact continuing h
  | succ j ih =>
    have f := ih.step (fun e => by cases e) (bonus_step _ _) (increase _ _ _ _)
    have g := leg f (Nat.le_refl _)
    exact g.step (fun e => by cases e) (move_step _ _) (back_zero _ (.move _) _ _)

theorem launch (h : n≤m) :
    simulation.Rel (down (amount n b) 0) (code.row (input m n b)) := by
  rw [encoded h]
  exact ⟨port m n,draining 0,At.down h (Nat.zero_le _)⟩

theorem realizes (h : n≤m) :
    Halts single done (down (amount n b) 0) ↔ detector.eventually (code.row (input m n b)) :=
  simulation.correct (launch h)

theorem outcome (h : n≤m) :
    Halts single done (down (amount n b) 0) ↔ b=true := by
  rw [realizes h]
  constructor
  · rintro ⟨u,e⟩
    exact ((report_eq h _).mp e).2
  exact fun g => ⟨_,(report_eq h _).mpr ⟨rfl,g⟩⟩

theorem all (y : Nat) : amount (y/2) (decide (y%2=0))=y := by
  by_cases h : y%2=0
  · rw [amount,decide_eq_true h]
    simp
    omega
  rw [amount,decide_eq_false h]
  simp
  omega

theorem uniform (m y : Nat) (h : y≤2*m+1) :
    let w := input m (y/2) (decide (y%2=0))
    simulation.Rel (down y 0) (code.row w) ∧
    (Halts single done (down y 0) ↔ detector.eventually (code.row w)) ∧
    (∀t,detector.fires (run (code.row w) t) ↔ t=report m ∧ y%2=0) := by
  have g : y/2≤m := by omega
  have a := launch (b:=decide (y%2=0)) g
  rw [all] at a
  refine ⟨a,simulation.correct a,?_⟩
  intro t
  rw [report_eq g,decide_eq_true_eq]

def atPort (m n : Nat) (b : Bool) := run (physical m n b) (tick n)
def sameWatch (n : Nat) := mark .down (draining (2*n))

theorem contactState (h : n≤m) (b : Bool) :
    watch (port m n) boot (physical m n b) (tick n)=sameWatch n ∧
    At (port m n) ⟨.down,2*n,(!b).toNat⟩ (draining (2*n)) (atPort m n b) := by
  have a := visits (b:=b) (i:=2*n) h (by unfold amount;omega)
  rw [show 11*(2*n)=tick n by unfold tick;omega] at a
  refine ⟨a.station,?_⟩
  have g := a.current
  rw [down,amount,Nat.add_sub_cancel_left] at g
  exact g

theorem alternative (h : n≤m) (b c : Bool) :
    let alt := Growth.replace (atPort m n b) (port m n) c
    alt=atPort m n c ∧
    (watch (port m n) (sameWatch n) alt 1).pc=
      (if c then .back (.test false) else .credit) ∧
    (∀u,detector.fires (run alt u) ↔ tick n+u=report m ∧ c=true) := by
  dsimp only [atPort]
  rw [interchange]
  refine ⟨rfl,?_,?_⟩
  · cases c
    · exact congrArg Watch.pc (drain_read (2*n) (raw m n false)).actual
    exact congrArg Watch.pc (drain_zero (2*n) (raw m n true)).actual
  intro u
  rw [←run_add,Relay.exact _ _ _ h]

theorem protectedFlight {v : Nat → Row} (e : v 0=atPort m n b)
    (q : Sluice.Front v (port m n) (travel m n)) :
    (∀u≤travel m n,¬detector.fires (v u)) ∧
    ∀u,detector.fires (run (v (travel m n)) u) ↔ u=residual m ∧ b=true := by
  have g := robust (by rw [e];exact ready m n b) q
  dsimp only at g
  rwa [e,atPort,raw] at g

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
