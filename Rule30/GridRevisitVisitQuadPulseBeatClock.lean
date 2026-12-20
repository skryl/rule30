import Rule30.GridRevisitVisitQuadPulseBeatOutput

/-!
A three-bit counter inside the longer receiver. Eight successive 96-tick transfers close the 73-cell plate. The raw low digit and the active boundary decision meet in an adjacent gate.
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

namespace Quad.Pulse.Beat.Divider
open Twin.Stage
open Field.Link

def phase (q : Fin 8) : Nat :=
  match q.val with
  | 0 => raw
  | 1 => 0x1e6c6be8fb16bf99b30
  | 2 => 0xc14a4a52c691e55b30
  | 3 => 0x18b2a0b08e135f09b30
  | 4 => 0xf2f97348e1f6505b30
  | 5 => 0x1c711d0722d55799b30
  | 6 => 0x1f4553c623f59655b30
  | _ => 0x683ae9a279c9709b30

def index (j : Nat) : Fin 8 := ⟨j%8,by omega⟩
def inc (q : Fin 8) := index (q.val+1)
def Holds (x : Tape) (n j : Nat) := Window x n 73 (phase (index j)).testBit

variable {x : Tape} {n i j : Nat}

private theorem one : ∀q : Fin 8,
    Repeat.manyBits (Field.stack 8) (phase q) % 2^73=phase (inc q) := by decide +kernel

theorem next (a : Running x n (8+i) false) (v : Holds x n j) : Holds (steps x 96) n (j+1) := by
  have h : trace (steps x 96) n 96=Field.stack 8 := a.pulses.split.1
  intro r l
  change drop (steps x 96) n r=_
  have u := fillLocalMany (x:=drop x n) (y:=(phase (index j)).testBit) v (Field.stack 8) r l
  have e := one (index j)
  rw [show inc (index j)=index (j+1) by apply Fin.ext;unfold inc index;simp] at e
  rw [Repeat.before,h,u,Repeat.many_ok,←e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

def Ready (x : Tape) (n i : Nat) := Running x n (8*i) false ∧ Prep x n

theorem Ready.first (a : Ready x n i) : Boot .rise x n i := ⟨a.1,split a.2⟩

theorem Ready.atIndex (a : Ready x n i) (l : j≤i) :
    Running (steps x (96*j)) n (8*(i-j)) false ∧ Holds (steps x (96*j)) n j := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Nat.sub_zero,steps] using a
  | succ j ih =>
    obtain ⟨h,g⟩ := ih (by omega)
    rw [show 8*(i-j)=8+(8*(i-(j+1))) by omega] at h
    rw [Nat.mul_succ,steps_add]
    exact ⟨h.delay,next h g⟩

theorem Ready.period (a : Ready x n i) (l : 8*j≤i) :
    Ready (steps x (768*j)) n (i-8*j) := by
  obtain ⟨h,g⟩ := a.atIndex l
  rw [show 96*(8*j)=768*j by omega] at h g
  rw [Holds,show index (8*j)=index 0 by apply Fin.ext;unfold index;simp] at g
  exact ⟨h,g⟩

end Quad.Pulse.Beat.Divider

end Rule30.Grid.Revisit.Visit
