import Rule30.GridRevisitVisitQuadPulseErase

/-!
A short physical path tests any positive number of new pulses, including one. The final contact reads the duration after clearing the old marker. The exact same 42 live operand cells are present at the test boundary.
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

namespace Quad.Pulse.ShortGate
open Twin.Stage
open Charge (bank balance erase)
open Field.Machine

def target (p q : Bool) := Quad.install 2 (p,q) (true,false) Odometer.blank
def slot (u : Nat) (s : Tape) :=
  bank u (beforeStep false false .hold (Fixed.preload 1 (reserve 1 s)))
def span (u : Nat) := 152*u+800+56
def wait (u : Nat) := 96*u+540+12

variable {x y s : Tape} {n u k : Nat} {h z p q : Bool}

theorem supply (hn : 2≤n) (a : Running x n 0 z) (l : drop x n=slot u s) :
    Running (steps x (wait u)) (n+span u) (2+Charge.delay u z) false ∧
    drop (steps x (wait u)) (n+span u)=s := by
  obtain ⟨f,e⟩ := balance (j:=u)
    (s:=beforeStep false false .hold (Fixed.preload 1 (reserve 1 s))) hn a l
  obtain ⟨v,t⟩ := erase (s:=Fixed.preload 1 (reserve 1 s)) (by omega) f e
  obtain ⟨w,d⟩ := Fixed.add3 1 (by omega) v t
  rw [show (if z then 0 else u)+3*1=1+(2+Charge.delay u z) by unfold Charge.delay;omega] at w
  have g := w.delay
  have j := w.pulses.split.1
  rw [wait,span,steps_add,steps_add _ (96*u) 540,←Nat.add_assoc,←Nat.add_assoc]
  refine ⟨g,?_⟩
  rw [Repeat.before,show trace _ _ _=_ from j,d,reserve,Field.stack,Repeat.packed]

theorem ahead (hn : 2≤n) (a : Running x n k h) (g : Arithmetic.Agree n x y) :
    Running y n k h := by
  have f := a.pulses.future.join (b:=Field.register h)
    (by rw [List.length_reverse,Field.stack,Field.train_size];exact a.mark.future)
  obtain ⟨e,v⟩ := Live.split (Race.Guard.agree hn f g)
  rw [At,Field.stack,Field.train_size] at e
  rw [Field.stack,Field.train_size] at v
  exact ⟨e,⟨v⟩⟩

def Ready (x : Tape) (n u : Nat) (z p q : Bool) :=
  Running x n (2+Charge.delay u z) false ∧ input x n (target p q)

theorem clip (hn : 2≤n) (a : Running x n 0 z)
    (f : Arithmetic.Agree (span u+42) (drop x n) (slot u (mount (target p q)))) :
    Ready (steps x (wait u)) (n+span u) u z p q := by
  let y := Rec.concat x n (slot u (mount (target p q)))
  have e : Arithmetic.Agree (n+span u+42) x y := by
    intro j l
    by_cases v : j<n
    · exact (if_pos v).symm
    unfold y
    rw [Rec.concat,if_neg v]
    have r := f (j-n) (by omega)
    rwa [drop,Nat.add_sub_of_le (by omega)] at r
  have g := ahead (y:=y) hn a (fun j l => e _ (by omega))
  obtain ⟨v,d⟩ := supply (u:=u) (s:=mount (target p q)) hn g (Rec.tail _ _ _)
  have h := Pulse.same e (wait u)
  refine ⟨ahead (by omega) v (fun j l => (h j (by omega)).symm),?_⟩
  intro j l
  rw [←d]
  exact h _ (by omega)

theorem Ready.panel (a : Ready x n u z p q) : Pulse.panel (steps x 8) n (target p q) := by
  have f : Future x n ((Dispatch.idle 8).reverse++(history.reverse.drop 8)++history.reverse) :=
    a.1.pulses.split.1.future
  rw [List.append_assoc] at f
  have w : trace (steps x 8) n 8=Dispatch.idle 8 := (Live.split f).1
  intro r l
  rw [Repeat.before,w]
  have q := fillLocalMany a.2 (Dispatch.idle 8) r l
  rw [mount,Repeat.packed] at q
  exact q

theorem Ready.test (a : Ready x n u z p q) (l : 0<u) :
    Contact (steps x 53) n (!z) p q true false := by
  have f : State (target p q) 2 (p,q) (true,false) := ready _ _ _ _
  cases z
  · have y := a.1
    rw [show 2+Charge.delay u false=count 0+(u-1+1) by unfold Charge.delay count;simp;omega] at y
    rw [show 53=8+45 by decide,steps_add]
    have z := Probe.extra (m:=0) (r:=u-1) y
    rw [show date 0=8 by rfl] at z
    exact Probe.waiting a.panel f z
  rw [show 53=8+45 by decide,steps_add]
  have e : Running x n 2 false := a.1
  exact sense a.panel f (border e).2

theorem Ready.retains (a : Ready x n u false p q) (l : 3≤u) :
    Running (steps x 60) n (u-3) false := by
  have f := a.1
  rw [show 2+Charge.delay u false=5+(u-3) by unfold Charge.delay;simp;omega] at f
  exact f.delay

end Quad.Pulse.ShortGate

end Rule30.Grid.Revisit.Visit
