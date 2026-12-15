import Rule30.TransitStrideWords

/-!
After a sufficiently long prefix of zero tape symbols the entire
remaining tape is invisible to the sets of observations at each depth.
The bound depends on the detector, the movement schedule and the
installation. It is independent of the remaining tape.
-/
namespace Rule30.Transit.Stride
open Rotor.Front.Pair.Compass
open ForwardSlice (Walk)
open Pulse (Word)
open CTS (Program)

def Erased (code : Word → Row) (d : Walk) (a : Int) (m z : Nat) :=
  ∃ N : Nat, ∀ n≥N, ∀ w : Word,
    views d a m z (code (zeros n++w))=views d a m z (code (zeros n))

variable {d : Walk} {m : Nat}

theorem Binary.erased (p : Program) (h : Stays d) (a : Int) (clock : 0<m) (z : Nat) :
    Erased (Queue.code p).row d a m z := by
  have blank : ∀ j>Queue.stop p, (Queue.panel p).e.seed j=false := HeadSplit.above _ _
  have r : Repeat (Queue.panel p).e.seed 2 (Queue.stop p+1) := by
    intro j l
    rw [(Pulse.dark blank 2).2 _ (by omega),blank _ (by omega)]
  obtain ⟨N,v⟩ := equal r (by decide) (by decide) h a clock z
  refine ⟨N,?_⟩
  intro n l w
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared]
  exact v _ _ ((Binary.common p n w).reduce l)

theorem Hex.erased (h : Stays d) (a : Int) (clock : 0<m) (z : Nat) :
    Erased Ring.code.row d a m z := by
  have r : Repeat HeadPilot.seed 26 0 := HeadPilot.reset
  obtain ⟨N,v⟩ := equal r (by decide) (by decide) h a clock z
  refine ⟨N,?_⟩
  intro n l w
  rw [Ring.encoded,Ring.encoded,Ring.row,Ring.row,HeadPilot.live,HeadPilot.live]
  exact v _ _ ((Hex.common n w).reduce l)

end Rule30.Transit.Stride
