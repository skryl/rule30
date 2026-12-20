import Rule30.GridRevisitVisitQuadPulseBeatTriadSide

/-!
A complete train with the periodic gain suffix determines its next transfer. A finite eastern shadow converts arbitrary-length ordinary two-cell histories back to the tape interface for the proof.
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
open Ruler (frame)
open Twin.Stage
open Three (East western)
open Field.Machine (Fixed.supply Fixed.start)

variable {x : Row} {y : Tape} {i n r k : Nat} {a : Trace} {b : Bool}

theorem gathered (q : ∀t,∀l:t<a.length,state (push (steps y t)) n=a[t]'l) :
    Future y n a := by
  induction a generalizing y with
  | nil => rfl
  | cons p a ih =>
    rw [future_cons]
    refine ⟨q 0 (by simp),ih ?_⟩
    intro j l
    have e := q (j+1) (by simpa using l)
    rw [List.getElem_cons_succ,show steps y (j+1)=steps y (1+j) by rw [Nat.add_comm],steps_add] at e
    exact e

theorem collect (h : East x 4) (f : Distance y n i) (p : drop y n=western x)
    (v : Shows x r a) (m : 2≤r) (d : a.length≤12*i) : Future y (n+r) a := by
  apply gathered
  intro t l
  have g := shadow h f p (t:=t) (by omega)
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le m
  rw [Nat.add_comm] at e
  subst r
  rw [←v t l,←Nat.add_assoc,Growth.decode,show n+j+1=n+(j+1) by omega]
  change Growth.triple (drop (steps y t) n j) (drop (steps y t) n (j+1))=trit _ _ _
  rw [g,trit,western,western,show (2-↑(j+2:Nat):Int)= -↑j by omega,
    show (1-↑(j+2:Nat):Int)= -↑(j+1:Nat) by omega]

theorem receive (h : East x 4) (f : Distance y n i) (p : drop y n=western x)
    (v : Train x r k b) (m : 2≤r) (l : k<i) : Running y (n+r) k b := by
  have e : ((stack k).reverse++Field.register b).length≤12*i := by
    have a : (Field.register b).length≤12 := by cases b <;> decide
    rw [List.length_append,List.length_reverse,stack,train_size]
    omega
  obtain ⟨g,q⟩ := Live.split (collect h f p v m e)
  rw [At,stack,train_size] at g
  rw [stack,train_size] at q
  exact ⟨g,⟨q⟩⟩

def Active (x : Row) (r i : Nat) (b : Bool) :=
  East x 4 ∧ Train x r i b ∧ drop (western x) r=Wake.stock

theorem Active.advance (a : Active x r i b) (hr : 2≤r) :
    Active (frame x 96) (r+152) (i+(!b).toNat) b := by
  let j := i+4
  let n := 16+56*j
  let y := Fixed.supply j false (western x)
  obtain ⟨h,q⟩ := Fixed.start j false (western x)
  have v := receive a.1 h.pulses q a.2.1 hr (by unfold j;omega)
  have u : drop y (n+r)=prefixTape Wake.gain Wake.stock := by
    rw [Rec.split,←Wake.copies]
    exact (congrArg (fun z => drop z r) q).trans a.2.2
  obtain ⟨f,g⟩ := Wake.advance (s:=Wake.stock) (by omega) v u Wake.stable
  have e := shadow a.1 h.pulses q (t:=96) (by unfold j;omega)
  rw [show 3*j=8+(3*i+4) by unfold j;omega] at h
  rw [Nat.add_assoc] at f
  rw [Nat.add_assoc,Rec.split,e] at g
  have p := periodic a.1 8
  exact ⟨p,report p h.delay.pulses e f (by omega) (by cases b <;> simp <;> omega),g⟩

def Grows (x : Row) (i : Nat) := Active x (port i) i false

theorem Grows.next (a : Grows x i) : Grows (frame x 96) (i+1) := by
  rw [Grows,port,Nat.mul_succ,←Nat.add_assoc]
  exact Active.advance a (by unfold port;omega)

theorem Grows.after (a : Grows x i) (k : Nat) :
    Grows (frame x (96*k)) (i+k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Ruler.origin,Nat.add_zero] using a
  | succ k ih => rw [Nat.mul_succ,Ruler.add,←Nat.add_assoc];exact ih.next

theorem primary : Grows (runFrom false) 0 := by
  have a := panel_ok false Wake.stock
  exact ⟨a.1.1,a.1.emit,a.2⟩

theorem Grows.status (a : Grows x i) : Status x i false := a.2.1

end Quad.Pulse.Beat.Toggle

end Rule30.Grid.Revisit.Visit
