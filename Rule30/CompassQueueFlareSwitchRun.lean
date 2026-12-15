import Rule30.CompassQueueFlareSwitchLive

/-! One simulation and one detector for the immediate and delayed
families. Preparation and the subsequent moving Queue commands are
separate clauses of the relation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open CTS (next Config halted)
open Pulse (Word)
open Relay (after copies tape)
open Prefix (alarm)

inductive Rel : Config program → Row → Prop
  | prior (m : Nat) (b : Bool) (u : Nat) (l : u≤depth m) :
      Rel (atStep (tape m b) u) (run (code.row (tape m b)) u)
  | single (b : Bool) : Rel (start [b]) (code.row [b])
  | promoted (m : Nat) :
      Rel (next (start (after m true))) (run (code.row (tape m true)) (depth m+6))
  | appended : Rel (next (start [true])) (run (code.row [true]) 98)
  | cycle (m u n : Nat) (h : readyAt m u n) : Rel (state m u) (reached m n)
  | vacant {s : Config program} {x : Row} : halted s → ¬alarm.eventually x → Rel s x

theorem finish {s : Config program} {x : Row} (a : Rel s x) (h : target.marked s) :
    alarm.eventually x := by
  cases a with
  | prior m b u l => exact False.elim ((active m b u l).2 h)
  | single b => have e : (0:Nat)=1 := congrArg Fin.val h.1;omega
  | promoted m =>
    rw [Prefix.hears,Key.atRest (arrival m true)]
    exact (surface ..).2
  | appended =>
    rw [Prefix.hears,Key.atRest (immediate [true] (by decide)).1]
    exact physical.2.1
  | cycle m u n _ => exact False.elim ((live m u).2 h)
  | vacant e _ => exact False.elim (Queue.silent (p:=target) e 0 h)

private theorem continueAt {m u n : Nat} (a : readyAt m u n) :
    ∃ k : Nat, 0<k ∧ Rel (next (state m u)) (run (reached m n) k) ∧
      ∀ j<k, ¬alarm.fires (run (reached m n) j) := by
  obtain ⟨t,p,_,z⟩ := activeMove a
  refine ⟨2*t,by omega,?_,fun j _ h => unheard _ _ ⟨j,h⟩⟩
  rw [state,atStep,←oneMore,reached,←run_add,Nat.add_assoc,←Nat.mul_add]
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
      exact (prior m b _ (by omega)).1
    rw [arrived]
    cases b with
    | false => exact continueAt (beginsAt m)
    | true =>
      refine ⟨6,by decide,?_,?_⟩
      · rw [←run_add];exact .promoted _
      intro j hj
      rw [←run_add]
      exact (prior m true _ (by omega)).1
  | single b =>
    cases b with
    | true =>
      exact ⟨98,by decide,.appended,fun j l g => hit.2 _ (by omega) ((Prefix.fires _).mp g)⟩
    | false =>
      have q : ¬rings (code.row [false]) := fun e =>
        (by have a := (short [false] (by decide)).1.mp e;contradiction)
      exact ⟨6,by decide,.vacant rfl (silent q _),fun j _ g => q ⟨j,(Prefix.fires _).mp g⟩⟩
  | promoted m => exact False.elim (h ⟨rfl,rfl⟩)
  | appended => exact False.elim (h ⟨rfl,rfl⟩)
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

theorem smallCase (w : Word) (h : w.length≤1) :
    Halts next target.marked (start w) ↔ alarm.eventually (code.row w) := by
  apply simulation.correct
  match w with
  | [] =>
    apply Rel.vacant (s:=start []) rfl
    rw [Prefix.hears,(short _ h).1]
    decide
  | [b] => exact Rel.single b
  | _::_::_ => simp at h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
