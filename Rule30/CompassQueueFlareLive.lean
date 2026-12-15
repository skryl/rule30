import Rule30.CompassQueueFlarePair

/-! A source simulation with arbitrarily many actual appends before
the mark. The negative run is live indefinitely. Its later commands
continue at the waits found by the raw Queue reader. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
open CTS (next Config halted)
open Prefix (alarm)

def orbit (m : Nat) (b : Bool) := clock (8*depth m) m b

def reached (m n : Nat) := run (board (8*depth m) (after m false)) (4*n)
def state (m u : Nat) := atStep (copies (m+1)) u
def readyAt (m u n : Nat) := (orbit m false).State (state m u) n

theorem activeMove {m u n : Nat} (a : readyAt m u n) :
    ∃ t,0<t ∧ (orbit m false).RawMove [1,1,2] ((orbit m false).row n) t ∧
      readyAt m (u+1) (n+t) := by
  obtain ⟨e,r⟩ := (orbit m false).rawTransition (loaded ..) a
  obtain ⟨t,h⟩ := e.mpr (live m u).1
  refine ⟨t,(r t h).1,h,?_⟩
  rw [readyAt,state,atStep,oneMore]
  exact (r t h).2

theorem begins (m : Nat) : readyAt m 0 0 :=
  (orbit m false).start (w:=after m false) rfl

theorem recurring (m u : Nat) : ∃ n, u≤n ∧ readyAt m u n := by
  induction u with
  | zero => exact ⟨0,by omega,begins _⟩
  | succ u ih =>
    obtain ⟨n,l,a⟩ := ih
    obtain ⟨t,h,_,b⟩ := activeMove a
    exact ⟨n+t,by omega,b⟩

theorem unheard (m n : Nat) : ¬alarm.eventually (reached m n) := by
  rw [Prefix.hears]
  rintro ⟨u,h⟩
  exact sheltered _ _ ⟨4*n+u,by rw [run_add];exact h⟩

inductive Rel : Config program → Row → Prop
  | prior (m : Nat) (b : Bool) (u : Nat) (l : u≤depth m) :
      Rel (atStep (tape m b) u) (run (code.row (tape m b)) u)
  | promoted (m : Nat) : Rel (next (start (after m true)))
      (run (board (8*depth m) (after m true)) 12)
  | cycle (m u n : Nat) (h : readyAt m u n) : Rel (state m u) (reached m n)
  | vacant {s : Config program} {x : Row} : halted s → ¬alarm.eventually x → Rel s x

theorem finish {s : Config program} {x : Row} (a : Rel s x) (h : target.marked s) :
    alarm.eventually x := by
  cases a with
  | prior m b u l =>
    cases b with
    | true => exact False.elim (((generated m).1 u l).2 h)
    | false => exact False.elim ((endless m u).2 h)
  | promoted m =>
    rw [Prefix.hears]
    exact (difference (8*depth m) m).1.rings
  | cycle m u n _ => exact False.elim ((live m u).2 h)
  | vacant e _ => exact False.elim (Queue.silent (p:=target) e 0 h)

private theorem continueAt {m u n : Nat} (a : readyAt m u n) :
    ∃ k : Nat, 0<k ∧ Rel (next (state m u)) (run (reached m n) k) ∧
      ∀ j<k, ¬alarm.fires (run (reached m n) j) := by
  obtain ⟨t,p,_,z⟩ := activeMove a
  refine ⟨4*t,by omega,?_,fun j _ h => unheard _ _ ⟨j,h⟩⟩
  rw [state,atStep,←oneMore,reached,←run_add,←Nat.mul_add]
  exact .cycle m (u+1) (n+t) z

theorem advance {s : Config program} {x : Row} (a : Rel s x) (h : ¬target.marked s) :
    ∃ k : Nat, 0<k ∧ Rel (next s) (run x k) ∧ ∀ j<k, ¬alarm.fires (run x j) := by
  cases a with
  | prior m b u l =>
    rcases Nat.lt_or_eq_of_le l with g|rfl
    · refine ⟨1,by decide,?_,?_⟩
      · rw [atStep,←oneMore,←run_add]
        exact .prior m b (u+1) g
      intro j hj
      rw [←run_add]
      exact quiet _ _ _ (by omega)
    rw [arrivalRow,(arrival ..).1]
    cases b with
    | false => exact continueAt (begins m)
    | true =>
      refine ⟨12,by decide,.promoted m,?_⟩
      exact fun j hj g => (sent (8*depth m) m).2 j (by omega) ((Prefix.fires _).mp g)
  | promoted m => exact False.elim (h ⟨rfl,rfl⟩)
  | cycle m u n z => exact continueAt z
  | vacant e f =>
    rw [show next s=s by rw [next,e]]
    refine ⟨1,by decide,.vacant e ?_,fun j _ g => f ⟨j,g⟩⟩
    rintro ⟨j,g⟩
    exact f ⟨1+j,by rw [run_add];exact g⟩

def simulation : Simulation (@next program) target.marked alarm where
  Rel := Rel
  finish := finish
  advance := advance

theorem localized (m : Nat) (b : Bool) :
    Halts next target.marked (start (tape m b)) ↔ alarm.eventually (code.row (tape m b)) :=
  simulation.correct (Rel.prior m b 0 (Nat.zero_le _))

theorem emptyCase : Halts next target.marked (start []) ↔ alarm.eventually (code.row []) :=
  simulation.correct (Rel.vacant rfl vacant)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
