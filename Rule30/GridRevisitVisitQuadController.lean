import Rule30.GridRevisitVisitQuadRun

/-!
The four-data-bit machine reuses both its command word and its data autonomously. The command, B, C and D return after sixteen operations with E inverted. Another sixteen restores the whole seven-bit register. The suffix behind it is arbitrary.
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

namespace Quad
open Ruler (frame)
open PairRegister (Data)
variable {x : Row} {k : Nat} {v w : Data}

def tail (w : Data) (s : Tape) : Tape
  | 0 => w.1
  | 1 => w.2
  | i+2 => s i

def install (k : Nat) (v w : Data) (s : Tape) := PairRegister.attach k v (tail w s)

theorem ready (k : Nat) (v w : Data) (s : Tape) :
    State (install k v w s) k v w :=
  ⟨PairRegister.loaded _ _ _, rfl⟩

def step (k : Nat) (z : Data × Data) :=
  (PairRegister.act k z.1,op k z.1 z.2)

def registers (k : Nat) (z : Data × Data) : Nat → Data × Data
  | 0 => z
  | j+1 => step (k+j) (registers k z j)

theorem State.cycles (h : State x k v w) (j : Nat) :
    let z := registers k (v,w) j
    State (frame x (98304*j)) (k+j) z.1 z.2 := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Ruler.origin,Nat.add_zero,registers] using h
  | succ j ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact ih.next

theorem State.read (h : State x k v w) (j : Nat) :
    let y := frame x (98304*j)
    Three.Shows y (k+j) ∧ Three.Shows (frame y 5) (k+j+1) ∧
    (PairRegister.pins y,high y)=registers k (v,w) j := by
  have r := h.cycles j
  exact ⟨r.pair.clock.showing,r.pair.clock.finish.showing,Prod.ext r.pair.data r.data⟩

theorem State.redirect (h : State x k v w) (i : Nat) : State (Three.write x i) i v w := by
  refine ⟨h.pair.change i,?_⟩
  rw [←h.data,high,high,Three.elsewhere _ _ _ (by unfold Three.slot;omega),
    Three.elsewhere _ _ _ (by unfold Three.slot;omega)]

theorem State.switch (h : State x k v w) (a : Bool) :
    State (PairRegister.setB x a) k (a,v.2) w := ⟨h.pair.switch a,h.data⟩

theorem wraps (k : Nat) (v w : Data) (j : Nat) :
    registers (k%8) (v,w) j=registers k (v,w) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [registers,registers,ih]
    simp only [step,PairRegister.act,op,toggleD,toggleE,show (k%8+j)%8=(k+j)%8 by omega]

theorem invert (k : Nat) (v w : Data) :
    registers k (v,w) 16=(v,w.1,!w.2) := by
  have f : ∀k : Fin 8, ∀b c d e : Bool,
      registers k ((b,c),(d,e)) 16=((b,c),d,!e) := by decide +kernel
  rw [←wraps]
  exact f ⟨_,by omega⟩ v.1 v.2 w.1 w.2

theorem State.complement (h : State x k v w) :
    State (frame x 1572864) k v (w.1,!w.2) := by
  have z := h.cycles 16
  rw [invert] at z
  exact ⟨h.pair.same,z.data⟩

theorem State.restored (h : State x k v w) :
    State (frame x 3145728) k v w := by
  rw [show 3145728=1572864+1572864 from rfl,Ruler.add]
  simpa only [Bool.not_not] using h.complement.complement

end Quad

end Rule30.Grid.Revisit.Visit
