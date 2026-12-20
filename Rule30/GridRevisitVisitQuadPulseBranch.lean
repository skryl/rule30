import Rule30.GridRevisitVisitQuadPulseCharge

/-!
The first unedited four-bit computation sets the duration of the second. The same initialized continuation supplies an independent second command and four-bit operand on both paths. A single edit at the first Toffoli output switches all the second computation's admitted reads.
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

namespace Quad.Pulse.Charge
open Ruler (frame)
open PairRegister (Data)
open Three (western)
open Power (epoch)

variable {x s : Tape} {n m u j : Nat} {b c h z : Bool} {y : Row} {k : Nat} {v w : Data}

def lay (i u : Nat) (b c h : Bool) (s : Tape) :=
  Power.load i (Switch.board b c (string u s)) h
def gap (i u : Nat) := epoch i+144+spend u
def landing (i u : Nat) := Power.start i+192+width u

theorem lead (i u : Nat) (b c h : Bool) (s : Tape) :
    let x := lay i u b c h s
    let t := contactDate (Power.length i)
    let n := Power.start i
    let v := location t n
    steps x (date (Power.length i-1)) (n+38)=(!b) ∧ steps x (epoch i) (n+38)=b ∧
    Rule30.run (row x) (t+1) (v-1)=writeC h b c := by
  obtain ⟨g,e,_,q,_⟩ := Switch.command i b c h (string u s)
  exact ⟨g,e,q⟩

theorem begin (i u : Nat) (b c h : Bool) (s : Tape) :
    let x := steps (lay i u b c h s) (gap i u)
    let n := landing i u
    let z := writeC h b c
    Running x n (count (duration u z)) z ∧ drop x n=s := by
  obtain ⟨g,f⟩ := Power.fresh (Switch.receiver h b c (string u s)) i
  dsimp only [lay,gap,landing]
  rw [steps_add]
  exact reload (by unfold Power.start;omega) g f

def copy (i u : Nat) (b c h z : Bool) (s : Tape) :=
  set (lay i u b c h s) (Power.start i) (epoch i+46) 39 z

theorem reroute (i u : Nat) (b c h z : Bool) (s : Tape) :
    let y := steps (copy i u b c h z s) (98+spend u)
    let n := landing i u
    Running y n (count (duration u z)) z ∧ drop y n=s := by
  obtain ⟨g,f⟩ := Power.mark (Switch.contactReceiver h b c (string u s)) i z
  dsimp only [copy,lay,landing]
  rw [steps_add]
  exact reload (by unfold Power.start;omega) g f

def Display (x : Tape) (n t k : Nat) (v : Data × Data) : Prop :=
  let u := steps x t
  u (n+33)=k.testBit 0 ∧ u (n+35)=k.testBit 1 ∧ u (n+37)=k.testBit 2 ∧
  (u (n+38),u (n+39))=v.1 ∧ (u (n+40),u (n+41))=v.2

theorem showStep (g : State y k v w) (p : Running x n (count m) z)
    (l : drop x n=mount y) (q : j≤m) :
    Display x n (date j) (k+j) (registers k (v,w) j) := by
  have e := kept p g.pair.clock.east (y:=y) (fun i _ => congrFun l i) q
  have a := g.cycles j
  obtain ⟨u,_,r,_,s⟩ := a.pair.clock.showing
  have join {a b c d : Bool} (p : a=c) (q : b=d) : (a,b)=(c,d) := by rw [p,q]
  refine ⟨(e 33 (by decide)).trans u,(e 35 (by decide)).trans r,(e 37 (by decide)).trans s,?_,?_⟩
  · exact (join (e 38 (by decide)) (e 39 (by decide))).trans a.pair.data
  exact (join (e 40 (by decide)) (e 41 (by decide))).trans a.data

theorem execute (i u : Nat) (b c h : Bool) (g : State y k v w) (j : Nat)
    (l : j≤duration u (writeC h b c)) :
    Display (lay i u b c h (mount y)) (landing i u) (gap i u+date j)
      (k+j) (registers k (v,w) j) := by
  obtain ⟨p,s⟩ := begin i u b c h (mount y)
  rw [Display,steps_add]
  exact showStep g p s l

theorem edited (i u : Nat) (b c h z : Bool) (g : State y k v w) (j : Nat)
    (l : j≤duration u z) :
    Display (copy i u b c h z (mount y)) (landing i u) (98+spend u+date j)
      (k+j) (registers k (v,w) j) := by
  obtain ⟨p,s⟩ := reroute i u b c h z (mount y)
  rw [Display,steps_add]
  exact showStep g p s l

end Quad.Pulse.Charge

end Rule30.Grid.Revisit.Visit
