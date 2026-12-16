import Rule30.CompassBellApertureSevenSoundPortRivetAbacusSeed

/-! Load the same 72-site recurrent window from either initial
XOR branch or from a one-site change in the ordinary medium. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Ballot
open Compass.Pulse (Word)
open Tally (Data unequal)

variable {x : Row} {p : Data} {w : Word} {b : Int} {t z k : Nat}

theorem matchAt (a : Lower x b t) (v : Has x (b+1) k z) :
    Gate.Match x b k t z := by
  intro i g
  by_cases r : i≤b
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i=b-↑j := ⟨(b-i).toNat,by omega⟩
    rw [a,lower]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=b+1+↑j := ⟨(i-b-1).toNat,by omega⟩
  rw [upper,v _ (by omega)]

theorem ready (a : Lower x b 12) (v : Has x (b+1) 617 z) (g : Builds z) :
    Train.Ready (run x 545) b := by
  obtain ⟨r,m⟩ := (matchAt a v).play g.1 (by decide)
  refine ⟨r.2.phase (by decide),fun i l=>?_⟩
  rw [←g.2,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,m.read (by omega)]

theorem Install.load (h : Install x p w) (u : unequal p=true) :
    Train.Ready (run x 545) (Abacus.sender w.length-164) := by
  have r : Has x (Abacus.sender w.length-164+1) 164 field := by
    intro i l
    rw [show Abacus.sender w.length-164+1+↑i=
      Abacus.sender w.length-↑(163-i:Nat) by omega,h.lower]
    exact sourceBits ⟨i,l⟩
  have v : Has x (Abacus.sender w.length-164+1+↑(164:Nat)) 453 (Tally.lane p) := by
    rw [show Abacus.sender w.length-164+1+↑(164:Nat)=Abacus.sender w.length+1 by omega]
    exact fun _ l=>h.pins _ (by unfold spacing;omega)
  have a := Fork.westward h.lower 4
  rw [show Abacus.sender w.length-41*↑(4:Nat)=Abacus.sender w.length-164 by omega] at a
  apply ready a (r.append v)
  rcases p with ⟨e,f⟩
  cases e <;> cases f
  · contradiction
  · exact buildRight
  · exact buildLeft
  · contradiction

def flip (x : Row) (b : Int) := Gate.switch x (b+50) true

theorem flipLower (a : Lower x b t) : Lower (flip x b) b t := by
  intro i
  rw [flip,Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false,a]

theorem editAt (h : Lower x (b+656) 6) :
    Has (flip x b) (b-123+1) 617 changed := by
  intro i l
  have f := editedBits ⟨i,l⟩
  dsimp only at f
  rw [f,flip,Gate.switch,Bool.and_true,
    show decide (b-123+1+↑i=b+50)=decide (i=172) by simp only [decide_eq_decide];omega,
    show b-123+1+↑i=b+656-↑(778-i:Nat) by omega,h]

theorem editReady (h : Lower x (b+656) 6) :
    Train.Ready (run (flip x b) 545) (b-123) := by
  have a := Fork.westward h 19
  rw [show b+656-41*↑(19:Nat)=b-123 by omega] at a
  have g : Lower (flip x b) (b-123) 12 := by
    intro i
    rw [flip,Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false,
      a.phase (u:=12) (by decide)]
  exact ready g (editAt h) buildEdited

theorem editArrival (h : Lower x (b+656) 6) :
    Canal.trace (flip x b) b 9 158 ∧ Pulse (run (flip x b) 158) b := by
  have a := Fork.westward h 16
  rw [show b+656-41*↑(16:Nat)=b by omega] at a
  have r : Has (flip x b) (b+1) 494 (changed >>> 123) := by
    intro i l
    rw [Nat.testBit_shiftRight,editAt h _ (by omega)]
    congr 1;omega
  exact (matchAt (flipLower (a.phase (u:=9) (by decide))) r).emit sendEdited (by decide)

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
