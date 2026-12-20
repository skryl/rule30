import Rule30.GridRevisitVisitWriteBoard
import Rule30.BobbinRelayRecFront

/-!
The stored target is freely settable. Changing just the initial
cell at −6 complements the live target at both ends of an instruction.
More generally, changing it partway through complements every later
read on that moving ray, leaving the five address cells unchanged.
-/
namespace Rule30.Grid.Revisit.Visit.Write
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
open Command (Opcode)

def change (x : Row) (t : Nat) := Rec.trial x t (↑t-6) (!(raw x t 5))

theorem persistent (x : Row) (t d : Nat) :
    let y := change x t
    let read := fun r : Nat => run y d (↑(t+d:Nat)-1-↑r)
    (∀k<5,read k=raw x (t+d) k) ∧ read 5=(!(raw x (t+d) 5)) := by
  obtain ⟨a,b⟩ := Rec.front x t (↑t-6) d
  have q : change x t=Rec.trial x t (↑t-6) (!(run x t (↑t-6))) := by
    rw [change,raw,show (↑t:Int)-1-↑(5:Nat)=↑t-6 by omega]
  rw [q]
  refine ⟨fun k l => b _ (by omega),?_⟩
  dsimp only
  unfold raw
  rw [show (↑(t+d:Nat):Int)-1-↑(5:Nat)=↑t-6+↑d by omega]
  exact a

theorem switch (x : Row) (d : Nat) :
    (∀k<5,raw (change x 0) d k=raw x d k) ∧
    raw (change x 0) d 5=(!(raw x d 5)) := by
  have h := persistent x 0 d
  rw [Nat.zero_add] at h
  exact h

theorem alternate (i a : Nat) (u : Opcode) :
    let x := change (picture i a u) 0
    (∀r<5,raw x (finish i) r=raw x (start i) r) ∧
    raw x (finish i) 5=(raw x (start i) 5 ^^ u.val.testBit ((a+i)%4)) := by
  obtain ⟨g,h⟩ := execute i a u
  obtain ⟨e,w⟩ := switch (picture i a u) (start i)
  obtain ⟨f,v⟩ := switch (picture i a u) (finish i)
  refine ⟨fun r l => (f _ l).trans ((g _ l).trans (e _ l).symm),?_⟩
  rw [v,h,w]
  exact (by decide : ∀a b,(!(a ^^ b))=((!a) ^^ b)) _ _

end Rule30.Grid.Revisit.Visit.Write
