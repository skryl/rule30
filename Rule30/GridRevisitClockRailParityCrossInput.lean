import Rule30.GridRevisitClockRailParityCross

/-!
The finite eastern prefix is made by inverse evolution. The preparation
count need not depend on either branch. Every cell through the gate and
all later instruction words can be common to the inputs.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

def extend (x : Tape) (n : Nat) : Tape := Rec.concat x n extension.testBit

def prepare (x : Tape) (n : Nat) (s : Tape) : Tape :=
  Rec.concat (passes (extend x n) 77) (n+520) (wire s)

variable {x : Tape} {n i j : Nat}

theorem installed (hn : 2≤n) (h : Joint x n i j false) (s : Tape) :
    let y := prepare x n s
    Joint (steps y 77) n i j false ∧ Window (steps y 77) n 520 extension.testBit ∧
    drop y (n+520)=wire s := by
  have u : ∀r<n+520,prepare x n s r=passes (extend x n) 77 r := fun r l => if_pos l
  have e := through u 77
  rw [cancel] at e
  refine ⟨Opposed.transport hn ?_ h,?_,Rec.tail _ _ _⟩
  · intro r l
    exact (if_pos l).symm.trans (e r (by omega)).symm
  intro r l
  exact (e (n+r) (by omega)).trans (congrFun (Rec.tail x extension.testBit n) r)

theorem prepared (hn : 2≤n) (p : 0<i) (h : Joint x n i j false) (s : Tape) :
    let y := prepare x n s
    Primed (steps y 541) (n+665) pulse (15*i) (Turn.lead (j != 0)) ∧
    drop (steps y 541) (n+665)=s := by
  obtain ⟨a,b,d⟩ := installed hn h s
  exact route hn p a b d

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
