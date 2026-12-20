import Rule30.GridRevisitVisitQuadPulseCopy

/-!
The live result reaches C two operations later. One more operation writes it on D and combines it with retained data on E. Every registered pulse after these operations remains available on the same boundary.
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

namespace Quad.Pulse.Copy

variable {x : Tape} {n r : Nat} {h b c : Bool}

def Flow (x : Tape) (n r t : Nat) (h b c z : Bool) :=
  steps x (date 2-t) (n+39)=z ∧
  steps x (date 3-t) (n+40)=z ∧
  steps x (date 3-t) (n+41)=(z ^^ ((!b) && c)) ∧
  Running (steps x (294912-t)) n (2+(r-24576)) h

def answer (b c : Bool) := c ^^ b

private theorem table (z b c : Bool) :
    let w := ((b,old b z),true,upper b c false z)
    (registers 2 w 2).1.2=z ∧
    (registers 2 w 3).2=(z,z ^^ ((!b) && c)) := by
  cases b <;> cases c <;> cases z <;> decide +kernel

private theorem pins {x : Tape} {n t : Nat} {q v : Bool}
    (p : (visible x n t).2=(q,v)) :
    steps x t (n+40)=q ∧ steps x t (n+41)=v :=
  ⟨congrArg Prod.fst p,congrArg Prod.snd p⟩

private theorem pin {x : Tape} {n t : Nat} {q : Bool}
    (p : (visible x n t).1.2=q) : steps x t (n+39)=q := p

theorem assigned (a : Installed x n r h b c true false) (hn : 2≤n)
    (u : 24576≤r) (z : Bool) : Flow (set x n 54 39 z) n r 54 h b c z := by
  have f := (a.edited hn z (j:=2) (by decide) (by omega)).1
  have g := a.edited hn z (j:=3) (by decide) (by omega)
  have p := (congrArg Prod.snd g.1).trans (table z b c).2
  have vv := pins p
  exact ⟨pin ((congrArg (fun q => q.1.2) f).trans (table z b c).1),
    vv.1,vv.2,g.2⟩

theorem result (a : Installed x n r h b c true false) (u : 24576≤r) :
    steps x 54 (n+39)=answer b c ∧ Flow x n r 0 h b c (answer b c) := by
  have f := a.visible (j:=2) (by omega)
  have g := a.visible (j:=3) (by omega)
  have v := table (answer b c) b c
  dsimp only at v
  rw [show old b (answer b c)=c by cases b <;> cases c <;> rfl,
      show upper b c false (answer b c)=false by cases b <;> cases c <;> rfl] at v
  have p := (congrArg Prod.snd g).trans v.2
  have vv := pins p
  refine ⟨(a.active (by omega)).toffoli.trans ?_,pin ((congrArg (fun q => q.1.2) f).trans v.1),
      vv.1,vv.2,(a.advance (j:=3) (by omega)).2⟩
  cases b <;> cases c <;> rfl

theorem natural (a : Installed x n r h b c true false) (u : 24576≤r) :
    steps x (date 3) (n+40)=(c ^^ b) ∧ steps x (date 3) (n+41)=(b && !c) := by
  have g := (result a u).2
  exact ⟨g.2.1,g.2.2.1.trans (by cases b <;> cases c <;> rfl)⟩

theorem launched (u j : Nat) (b c h p q : Bool) (w : 24576≤u)
    (l : writeC h b c=false) :
    let t := ShortGate.endTime u j
    let n := ShortGate.cut u j
    let x := steps (ShortGate.board u j b c h p q) t
    steps x 54 (n+39)=answer p q ∧ Flow x n u 0 false p q (answer p q) ∧
    ∀z, Flow (set x n 54 39 z) n u 54 false p q z := by
  have a := ShortGate.activated u j b c h p q
  rw [l] at a
  have y : Installed (steps (ShortGate.board u j b c h p q) (ShortGate.endTime u j))
      (ShortGate.cut u j) u false p q true false := a
  have z := result y w
  exact ⟨z.1,z.2,assigned y (by unfold ShortGate.cut;omega) w⟩

end Quad.Pulse.Copy

end Rule30.Grid.Revisit.Visit
