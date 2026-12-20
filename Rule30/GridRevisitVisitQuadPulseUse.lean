import Rule30.GridRevisitVisitQuadPulseGate

/-!
A marker-triggered Toffoli update at C followed by a controlled E update. The two successive physical contacts can also be tested independently by replacing one cell on the running row.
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

namespace Quad.Pulse
open PairRegister (Data)
open Ruler (frame)

def writeC (h b c : Bool) := c ^^ (h && b)
def writeE (h b c d e : Bool) := e ^^ (if d then !writeC h b c else b)
def viaC (b c d e z : Bool) := (e ^^ (if b then d else c)) ^^ ((b ^^ d) || z)

variable {x : Tape} {y : Row} {n m : Nat} {b c d e h : Bool}

theorem Contact.toffoli (p : Contact x n h b c d e) :
    push x (n+39)=writeC h b c := by
  rw [show n+39=n+37+2 by omega,push,p.bit,p.mask,p.key]
  cases h <;> cases b <;> cases c <;> rfl

theorem Contact.consume (p : Contact x n h b c d e) :
    push (push x) (n+41)=writeE h b c d e := by
  rw [show n+41=n+39+2 by omega,push,p.gate,p.guard,p.toffoli]
  cases h <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem Contact.setH (p : Contact x n h b c d e) (a : Bool) :
    Contact (RingScan.replace x (n+37) (!a)) n a b c d e := by
  constructor
  · exact if_pos rfl
  · exact (if_neg (by omega : n+38≠n+37)).trans p.mask
  · exact (if_neg (by omega : n+39≠n+37)).trans p.bit
  · rw [←p.guard,show n+40=n+38+2 by omega,push,push]
    simp [RingScan.replace]
  · rw [←p.gate,show n+41=n+39+2 by omega,push,push]
    simp [RingScan.replace]

theorem Contact.setC (p : Contact x n h b c d e) (z : Bool) :
    push (RingScan.replace (push x) (n+39) z) (n+41)=viaC b c d e z := by
  rw [show n+41=n+39+2 by omega,push]
  simp only [RingScan.replace,if_neg (by omega : n+39+2≠n+39),
    if_neg (by omega : n+39+1≠n+39),if_pos rfl,p.gate,p.guard]
  rfl

def contactDate (m : Nat) := date m+45

theorem contact (a : Running x n (count m) h) (p : Three.East y 0) (s : input x n y)
    (u : State (frame y (98304*m)) 2 (b,c) (d,e)) :
    Contact (steps x (contactDate m)) n h b c d e := by
  obtain ⟨r,f⟩ := run a p s
  rw [contactDate,steps_add]
  exact sense r u f

def location (t n : Nat) : Int := ↑t-↑(n+37:Nat)

theorem observe {t : Nat} (p : Contact (steps x t) n h b c d e) :
    let j := location t n
    Rule30.run (row x) t j=(!h) ∧
    Rule30.run (row x) (t+1) (j-1)=writeC h b c ∧
    Rule30.run (row x) (t+2) (j-2)=writeE h b c d e := by
  have a : atTime x t (n+37)=(!h) := by rw [run_eq];exact p.key
  have f : atTime x (t+1) (n+39)=writeC h b c := by
    rw [run_eq,steps_add];exact p.toffoli
  have g : atTime x (t+2) (n+41)=writeE h b c d e := by
    rw [run_eq,steps_add];exact p.consume
  simp only [atTime,Cascade.frame,Int.zero_add] at a f g
  rw [show (↑(t+1:Nat)-↑(n+39:Nat):Int)=location t n-1 by unfold location;omega] at f
  rw [show (↑(t+2:Nat)-↑(n+41:Nat):Int)=location t n-2 by unfold location;omega] at g
  exact ⟨a,f,g⟩

theorem control {t : Nat} (p : Contact (steps x t) n h b c d e) (a z : Bool) :
    let j := location t n
    let y := Rec.trial (row x) t j (!a)
    let w := Rec.trial (row x) (t+1) (j-1) z
    Rule30.run y 1 (j-1)=writeC a b c ∧
    Rule30.run y 2 (j-2)=writeE a b c d e ∧
    Rule30.run w 1 (j-2)=viaC b c d e z := by
  have r := Rec.placed x (n+37) t (!a) (t+1) (n+39) (by omega)
  have u := Rec.placed x (n+37) t (!a) (t+2) (n+41) (by omega)
  have v := Rec.placed x (n+39) (t+1) z (t+2) (n+41) (by omega)
  have r1 : (↑(t+1:Nat)-↑(n+39:Nat):Int)=location t n-1 := by unfold location;omega
  have r2 : (↑(t+2:Nat)-↑(n+41:Nat):Int)=location t n-2 := by unfold location;omega
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq,run_eq,r1] at r
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq,run_eq,r2] at u
  rw [show t+2-(t+1)=1 by omega,Rec.edited,run_eq,run_eq,r1,r2] at v
  exact ⟨r.symm.trans (p.setH a).toffoli,u.symm.trans (p.setH a).consume,v.symm.trans (p.setC z)⟩

end Quad.Pulse

end Rule30.Grid.Revisit.Visit
