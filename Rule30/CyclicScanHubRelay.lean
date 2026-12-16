import Rule30.CyclicScanBusChain
import Rule30.ForwardLoomBraidRelayPins

/-! Use the easternmost live scan bit as Braid's latch. Rebuild first,
then read. Both original input sites and the register remain physical. -/
namespace Rule30.CyclicScan.Hub
open ForwardLoom.Braid
open ForwardLoom.Braid.Relay (Mode live Holds rebuild readGate)
open Routing.Op (LeftEq)
set_option Elab.async false

abbrev Step := Mode × Bool
abbrev Entry := Vote.Ready

def shell (j : Int) (c : Row) : Row := fun i =>
  if i<j-8 then c (i-(j-8)) else (18:Nat).testBit (i-(j-8)).toNat

def load (p : Step) (c : Row) := (rebuild p.2).load ((readGate p.1).load c)
def step (p : Step) (d : Bool) := p.1.eval d p.2

theorem low (j : Int) (c : Row) : shell j c (j-1)=false := by
  rw [shell,if_neg (by omega),show (j-1-(j-8)).toNat=7 by omega];decide

variable {j : Int} {x c : Row} {d : Bool} {p : Step}

theorem Entry.packet (h : Entry x j (shell j c) d) :
    LeftEq (view x (j-8)) c ∧ Block (view x (j-8)) (live d) := by
  constructor
  · intro i l
    rw [view,h.1 _ (by omega),shell,if_pos (by omega),show j-8+i-(j-8)=i by omega]
  intro i l
  rw [Int.zero_add,view]
  have u := Bus.pins false d
  by_cases a : i<7
  · rw [h.1 _ (by omega),shell,if_neg (by omega),show (j-8+↑i-(j-8)).toNat=i by omega]
    exact u.2.2.2 ⟨i,a⟩
  rcases show i=7 ∨ i=8 by omega with rfl|rfl
  · rw [show j-8+↑(7:Nat)=j-1 by omega,h.2.1];exact u.2.1
  rw [show j-8+↑(8:Nat)=j by omega,h.2.2];exact u.2.2.1

theorem pack (g : LeftEq (view x (j-8)) c) (h : Block (view x (j-8)) (live d)) :
    Entry x j (shell j c) d := by
  have u := Bus.pins false d
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [shell]
    split
    next a =>
      have v := g (i-(j-8)) (by omega)
      rwa [view,show j-8+(i-(j-8))=i by omega] at v
    let k := (i-(j-8)).toNat
    have z := h k (by unfold k;omega)
    rw [Int.zero_add,view,show j-8+↑k=i by unfold k;omega] at z
    exact z.symm.trans (u.2.2.2 ⟨k,by unfold k;omega⟩)
  · have z := h 7 (by decide)
    rw [Int.zero_add,view,show j-8+↑(7:Nat)=j-1 by omega] at z
    exact z.symm.trans u.2.1
  have z := Relay.register h
  rwa [view,show j-8+8=j by omega] at z

theorem Entry.restore (h : Entry x j (shell j (load p c)) d) :
    LeftEq (view (run x 12) (j-18)) ((readGate p.1).load c) ∧
    Holds (view (run x 12) (j-18)) d p.2 := by
  obtain ⟨a,b⟩ := h.packet
  unfold load at a
  have r := Relay.reset a b
  have f : Relay.resetRow (view x (j-8))=view (run x 12) (j-18) := by
    rw [Relay.resetRow,view_run]
    funext i
    simp only [view]
    congr 1
    omega
  rw [f] at r
  exact r

theorem Entry.cells (h : Entry x j (shell j (load p c)) d) :
    run x 12 (j-5)=d ∧ run x 12 (j-18)=p.2 ∧ run x 12 (j-10)=false := by
  have r := h.restore.2.atCells
  simp only [view,Int.add_zero,show j-18+13=j-5 by omega,show j-18+8=j-10 by omega] at r
  exact r

theorem Entry.next (h : Entry x j (shell j (load p c)) d) :
    Entry (run x 29) (j-16) (shell (j-16) c) (step p d) := by
  obtain ⟨a,b⟩ := h.restore
  have r := Relay.read a b
  have f : Relay.readRow (view (run x 12) (j-18))=view (run x 29) (j-16-8) := by
    rw [Relay.readRow,view_run,←run_add]
    funext i
    simp only [view]
    congr 1
    omega
  rw [f] at r
  exact pack r.1 r.2

end Rule30.CyclicScan.Hub
