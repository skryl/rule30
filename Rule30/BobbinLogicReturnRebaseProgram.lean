import Rule30.BobbinLogicReturnRebaseBound
import Rule30.BobbinLogicTailResonanceQuotientCycle

/-! A three-state program using only the live low digits 0 and 1.
The source itself generates each following population. The installer
still supplies a finite tree of controllers of the requested depth. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Parity
open Calls.Tail.Resonance.Quotient (site entry link runtime endStep finalCost)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 700000

def answer (b : Bool) : State := if b then ⟨0,[]⟩ else ⟨0,[0]⟩

theorem result (b : Bool) : drains (answer b) ↔ b=true := by
  cases b with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨0,rfl⟩⟩
  | false =>
    have eq (n : Nat) : turns (answer false) n=answer false := by
      induction n with
      | zero => rfl
      | succ n ih => rw [turns,ih];rfl
    constructor
    · rintro ⟨n,e⟩
      rw [eq] at e
      contradiction
    intro e
    contradiction

def arms (c : Mode → Tape) : Mode → Bool → Tape
  | .scale,false => link 5 0 0 (c .scale) false
  | .scale,true => link 0 0 0 (c (.strip true)) true
  | .strip b,false => link 0 0 0 (c (.strip (!b))) false
  | .strip b,true => Calls.Tail.Resonance.Quotient.finish true (answer b)

def compile : Nat → Mode → Tape
  | 0,_ => [0]
  | d+1,s => site 0 (arms (compile d) s)

def reaches (d : Nat) (s : Mode) (n : Nat) := drains (entry 0 (compile d s) n)

theorem advance (d : Nat) (s : Mode) (n : Nat) (b : Bool) (m : Fin 6) (t : Mode)
    (h : arms (compile d) s b=link m 0 0 (compile d t) b) :
    reaches (d+1) s (Calls.Tail.Resonance.Quotient.count n b) ↔
      reaches d t (scalar m*n) := by
  have g := Calls.Tail.Resonance.Quotient.tick n b 0 0 (arms (compile d) s) m 0 (compile d t) h
  rw [Nat.zero_add] at g
  unfold reaches
  rw [compile,Depth.drop _ (runtime b m+1),turns,g]
  exact (Depth.drop _ 1).symm

theorem valid : Laws reaches := by
  intro d n
  refine ⟨?_,?_,?_,?_⟩
  · exact advance d .scale n false 5 .scale rfl
  · simpa only [Calls.Tail.Resonance.Quotient.count,show Subst.Ramp.label true=1 by rfl,
      show scalar 0=1 by rfl,Nat.one_mul] using
      advance d .scale n true 0 (.strip true) rfl
  · intro b
    have e := advance d (.strip b) n false 0 (.strip (!b)) rfl
    rw [show scalar 0=1 by rfl,Nat.one_mul] at e
    exact e
  · intro b
    have e := endStep n true 0 (arms (compile d) (.strip b)) (answer b) rfl
    unfold reaches
    rw [compile,Depth.drop _ (finalCost true),show 5*n+1=Calls.Tail.Resonance.Quotient.count n true by
      rfl,e,result]

def input (d n : Nat) := Reader.tape (compile d .scale) n

theorem bounded {d : Nat} (t z : Nat) (h : size t z+t+2≤d) :
    (∃u,line Bobbin.source (input d (5^(size t z))) u=[]) ↔ even t=true := by
  rw [Fifo.halt,input,Reader.tape,Energy.install]
  exact executes valid t z h

theorem lower {s d : Nat} (h : 7*s+2≤d) (a : Calls.Valuation.Automaton s) :
    ¬∀t z, size t z≤6*s →
      let w := input d (5^(size t z))
      a.verdict w ↔ ∃u,line Bobbin.source w u=[] := by
  intro good
  apply Reader.fails a (compile d .scale)
  intro t z l
  exact (good t z l).trans (bounded t z (enough l h))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Parity
