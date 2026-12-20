import Rule30.GridRevisitVisitQuadPulseBeatToggle

/-!
The phase-four period-20 east half-line supplies Q forever. A physical pulse and marker are defined by their ordinary two-cell histories. Finite proofs for a long enough matching Q train apply at any time on this one infinite orbit.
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

namespace Quad.Pulse.Beat.Toggle
open Three (East western)
open Ruler (frame)
open Twin.Stage

def board (v : Tape) : Row := fun i => if 0<i then Three.wind 4 i else v (-i).toNat
def strip (t : Nat) := Dispatch.idle (t%12) ++ stack (t/12)
def trit (x : Row) (r t : Nat) :=
  triple (frame x t (2-↑r)) (frame x t (1-↑r))
def Shows (x : Row) (r : Nat) (a : Trace) :=
  ∀t,∀l:t<a.length,trit x r t=a[t]'l
def Train (x : Row) (r i : Nat) (b : Bool) :=
  Shows x r ((stack i).reverse++Field.register b)

variable {x : Row} {y : Tape} {n i r t : Nat} {b : Bool} {a : Trace}

theorem installed (v : Tape) : East (board v) 4 ∧ western (board v)=v := by
  refine ⟨fun _ l => if_pos l,?_⟩
  funext j
  rw [western,board,if_neg (by omega),Int.neg_neg]
  simp

theorem periodic (h : East x 4) (j : Nat) : East (frame x (12*j)) 4 := by
  intro z l
  rw [h.stays _ _ l]
  unfold Three.wind Three.phaseBit
  rw [show (4+12*j)%12=4%12 by omega]

theorem historyStep (t : Nat) : strip (t+1)=Dispatch.wire t :: strip t := by
  have f : ∀r : Fin 12,Dispatch.idle (r.val+1)=Dispatch.wire r :: Dispatch.idle r := by
    decide +kernel
  have g : Dispatch.wire (t%12)=Dispatch.wire t := by unfold Dispatch.wire;congr 1;omega
  have e := f ⟨t%12,by omega⟩
  dsimp only at e;rw [g] at e
  unfold strip
  rw [←List.cons_append,e.symm]
  by_cases l : t%12=11
  · rw [show (t+1)%12=0 by omega,show (t+1)/12=t/12+1 by omega,l];rfl
  rw [show (t+1)%12=t%12+1 by omega,show (t+1)/12=t/12 by omega]

theorem action (h : East x 4) (t : Nat) :
    western (frame x t)=fillTrace (strip t) (western x) := by
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    rw [Three.western_next,(h.stays t).input,ih,historyStep,
      show Dispatch.wire (8+(4+t))=Dispatch.wire t by unfold Dispatch.wire;congr 1;omega]
    rfl

theorem multiple (j : Nat) : strip (12*j)=stack j := by
  rw [strip,show 12*j%12=0 by omega,show 12*j/12=j by omega];rfl

theorem clock (h : East x 4) (j : Nat) :
    western (frame x (12*j))=fillTrace (stack j) (western x) := by rw [action h,multiple]

theorem early {s : Nat} (h : trace (steps y t) n t=strip t) (l : s≤t) :
    trace (steps y s) n s=strip s := by
  induction t with
  | zero => rw [show s=0 by omega];rfl
  | succ t ih =>
    by_cases e : s=t+1
    · rwa [e]
    rw [trace,show scan (steps y (t+1))=steps y t from recover _,historyStep] at h
    exact ih (List.cons.inj h).2 (by omega)

theorem shadow (h : East x 4) (f : Distance y n i) (p : drop y n=western x) (l : t≤12*i) :
    drop (steps y t) n=western (frame x t) := by
  have u : trace (steps y (12*i)) n (12*i)=strip (12*i) := by rw [multiple];exact f
  rw [Repeat.before,early u l,p,action h]

theorem sample (h : Future y n a) (l : t<a.length) :
    state (push (steps y t)) n=a[t]'l := by
  induction a generalizing y t with
  | nil => simp at l
  | cons q a ih =>
    rw [future_cons] at h
    cases t with
    | zero => exact h.1
    | succ t =>
      rw [List.getElem_cons_succ,show t+1=1+t by omega,steps_add]
      exact ih h.2 (by simpa using l)

theorem expose (h : East x 4) (f : Distance y n i) (p : drop y n=western x)
    (v : Future y (n+r) a) (m : 2≤r) (d : a.length≤12*i) : Shows x r a := by
  intro t l
  have g := shadow h f p (t:=t) (by omega)
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le m
  rw [Nat.add_comm] at e
  subst r
  rw [←sample v l,←Nat.add_assoc,Growth.decode,show n+j+1=n+(j+1) by omega]
  change trit _ _ _=triple (drop (steps y t) n j) (drop (steps y t) n (j+1))
  rw [g,trit,western,western,show (2-↑(j+2:Nat):Int)= -↑j by omega,
    show (1-↑(j+2:Nat):Int)= -↑(j+1:Nat) by omega]

theorem report (h : East x 4) (f : Distance y n i) (p : drop y n=western x)
    {k : Nat} (v : Running y (n+r) k b) (m : 2≤r) (l : k<i) : Train x r k b := by
  apply expose h f p _ m
  · have a : (Field.register b).length≤12 := by cases b <;> decide
    rw [List.length_append,List.length_reverse,stack,train_size]
    omega
  apply v.pulses.future.join
  rw [List.length_reverse,stack,train_size]
  exact v.mark.future

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
