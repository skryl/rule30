import Rule30.GridRevisitVisitQuadPulseBeatMeetLoopPeriodic

/-!
Any finite number of reloads can share their row with a separately chosen rising count. Every pulse train of the rising counter remains intact for all later times. The finite projection follows from one-sided dependence, without cutting off the temporal history of the final train.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Loop
open Ruler (frame)
open Three (western)

def fit (f : Program) (d : Nat) := ray f d-36
def joint (f : Program) (h j d : Nat) :=
  place h j 0 (fit f d) (code f 0)
def cut (f : Program) (h i : Nat) := width h+fit f i
def exactInput (f : Program) (h : Nat) :=
  board (Rec.concat (western (Meet.load h 0)) (width h) (code f 0))

variable {f : Program} {h j d i : Nat}

theorem fit_zero (f : Program) : fit f 0=0 := rfl

theorem fit_succ (f : Program) (i : Nat) : fit f (i+1)=fit f i+(f i).size := by
  have g : 36≤ray f i := by
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => rw [ray];unfold Op.size;omega
  rw [fit,fit,ray];omega

theorem correct (l : Legal f h) (i : Nat) :
    Machine (frame (exactInput f h) (date f i)) (cut f h i) (value f h i) (code f i) := by
  induction i with
  | zero =>
    rw [date,Ruler.origin,cut,fit_zero,Nat.add_zero,value]
    refine ⟨Meet.space _,?_,by rw [exactInput,(installed _).2,Rec.tail]⟩
    have e : ∀z : Int,z≥1-↑(width h) → exactInput f h z=Meet.load h 0 z := by
      intro z d
      by_cases q : 0<z
      · exact ((installed _).1 _ q).trans ((exterior _ _).1 _ q).symm
      let r := (-z).toNat
      rw [show z= -↑r by unfold r;omega]
      change western (exactInput f h) r=western (Meet.load h 0) r
      rw [exactInput,(installed _).2]
      exact if_pos (by unfold r;omega)
    intro t q
    rw [←front h 0 t q,trit,trit,Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  | succ i ih =>
    rw [open_code f i] at ih
    rw [date,Ruler.add,value,cut,fit_succ,←Nat.add_assoc]
    exact ih.step (l i)

theorem same_until (f : Program) (h j d : Nat) (t : Nat) :
    ∀z : Int,z≥1-↑(cut f h d) → frame (joint f h j d) t z=frame (exactInput f h) t z := by
  apply Ruler.same
  intro z l
  by_cases a : 0<z
  · exact ((installed _).1 _ a).trans ((installed _).1 _ a).symm
  let r := (-z).toNat
  rw [show z= -↑r by unfold r;omega]
  change western (joint f h j d) r=western (exactInput f h) r
  have p : r<width h+fit f d := by unfold r;unfold cut at l;omega
  rw [joint,place,fill,withBits,exactInput,(installed _).2,(installed _).2,
    Rec.concat,if_pos p,Rec.concat,Rec.concat]
  split
  · rename_i k
    rw [Meet.load,Meet.load,Nest.Splice.load,Nest.Splice.load,
      (installed _).2,(installed _).2,Rec.concat,Rec.concat,if_pos k,if_pos k]
  rfl

theorem trains (l : Legal f h) (p : i≤d) (j : Nat) :
    Remain (frame (joint f h j d) (date f i)) (cut f h i) (value f h i) := by
  have e : cut f h i≤cut f h d := by
    by_cases a : i=d
    · rw [a];omega
    have := (increasing f (show i<d by omega)).2
    unfold cut fit;omega
  intro t q
  rw [←(correct l i).live t q,trit,trit,←Ruler.add,←Ruler.add,
    same_until f h j d _ _ (by omega),same_until f h j d _ _ (by omega)]

theorem gates (l : Legal f h) (p : i<d) (j : Nat) :
    western (frame (joint f h j d) (writeTime f i)) (cut f h i+30)=(f i).test (value f h i) := by
  have e : fit f (i+1)≤fit f d := by
    by_cases a : i+1=d
    · rw [a];omega
    have := (increasing f (show i+1<d by omega)).2
    unfold fit;omega
  rw [fit_succ] at e
  have g := correct l i
  rw [open_code f i] at g
  rw [western,same_until f h j d _ _ (by unfold cut;unfold Op.size at e;omega),writeTime,Ruler.add]
  exact g.gate (l i)

theorem independent (l : Legal f h) (q : fit f d≤room j) :
    let x := joint f h j d
    (∀r,Active (frame x (96*r)) (width h+port (j+r)) (j+r) false) ∧
    (∀i≤d,Remain (frame x (date f i)) (cut f h i) (value f h i)) ∧
    ∀i<d,western (frame x (writeTime f i)) (cut f h i+30)=(f i).test (value f h i) :=
  ⟨Lane.outer _ _ _ _ _ q,fun _ p => trains l p j,fun _ p => gates l p j⟩

end Quad.Pulse.Beat.Toggle.Meet.Lane.Loop

end Rule30.Grid.Revisit.Visit
