import Rule30.GridRevisitVisitQuadPulseRecallRun

/-!
A common western register, handoff and continuation for arbitrarily many active reads. Only copies of a constant 56-cell supply are added. Both outer tails remain blank.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Recall
open Field.Machine (Fixed.supply Fixed.start)
open Arithmetic (Agree)
open Twin.Stage

def copies (r i : Nat) := lane (192+r) i+1
def start (r i : Nat) := 16+56*copies r i
def prep (r : Nat) (b c : Bool) (s : Tape) :=
  Rec.concat (reserve 1 (Repeat.unscan (Dispatch.idle 8) (Switch.board b c s))) (192+r) Odometer.blank
def load (r i : Nat) (h b c : Bool) (s : Tape) :=
  Fixed.supply (copies r i) h (prep r b c s)

theorem loaded (r i : Nat) (h b c : Bool) (s : Tape) :
    Gate (steps (load r i h b c s) 12) (start r i) r (3*i) h b c s := by
  have q : 3*copies r i=1+(lane (192+r) (3*i)+(2+0)) := by
    unfold copies lane
    rw [Nat.mul_left_comm (2^(192+r)) 3 i]
    omega
  obtain ⟨a,f⟩ := Fixed.start (copies r i) h (prep r b c s)
  rw [q] at a
  have u := a.delay
  have z := u
  rw [show lane (192+r) (3*i)+(2+0)=2+lane (192+r) (3*i) by omega] at z
  have w := (first z).1
  have m : trace (steps (load r i h b c s) 12) (start r i) 12=stack 1 := a.pulses.split.1
  change trace (steps (steps (load r i h b c s) 12) 8) (start r i) 8=Dispatch.idle 8 at w
  refine ⟨u,?_⟩
  rw [Repeat.before,w,Repeat.before,m,load,start,f]
  have e : Agree (192+r) (prep r b c s)
      (reserve 1 (Repeat.unscan (Dispatch.idle 8) (Switch.board b c s))) := fun _ l => if_pos l
  have d := fillLocalMany (fillLocalMany e (stack 1)) (Dispatch.idle 8)
  rw [reserve,Repeat.packed,Repeat.packed] at d
  exact d

theorem finite (r i : Nat) (h b c : Bool) (s : Tape) (j : Nat) :
    load r i h b c s (start r i+(192+r)+j)=false := by
  rw [Nat.add_assoc]
  change drop (Fixed.supply _ _ (prep r b c s)) (16+56*copies r i) (192+r+j)=_
  rw [(Fixed.start _ _ _).2,prep,Rec.concat,if_neg (by omega)]
  rfl

theorem marker (r i : Nat) (h b c : Bool) (s : Tape) (j : Nat) :
    load r i h b c s j=if j=9 then h else load r i false b c s j := by
  have e : ∀u : Fin 16, ∀v : Bool, (Field.head v).testBit u.val=
      if u.val=9 then v else (Field.head false).testBit u.val := by decide +kernel
  unfold load Fixed.supply
  by_cases t : j<16
  · rw [Rec.concat,Rec.concat,if_pos t,if_pos t];exact e ⟨j,t⟩ h
  rw [Rec.concat,Rec.concat,if_neg t,if_neg t,if_neg (by omega)]

theorem natural (r i : Nat) (h b c : Bool) (s : Tape) :
    let x := load r i h b c s
    let n := start r i
    let y := steps x (12+(span (192+r) (3*i)+152))
    Running y (n+192) 0 (writeC h b c) ∧ Agree r (drop y (n+192)) s := by
  dsimp only
  rw [steps_add]
  exact (loaded r i h b c s).release (by unfold start;omega)

end Quad.Pulse.Recall

end Rule30.Grid.Revisit.Visit
