import Rule30.GridRevisitVisitQuadClock

/-!
The command moves four separately writable bits. E is the last bit and remains free throughout the verification. In particular phase 1 computes a nonlinear reversible gate on E, D and B.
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
open PairRegister (Data attach delayed ordered contents)
open Three (western)
open Ruler (frame)

def toggleD (k : Nat) (v : Data) : Bool :=
  let (b,c) := v
  match k%8 with
  | 0 => !c
  | 1 | 7 => true
  | 2 | 5 => c
  | 3 | 4 => b==c
  | _ => b ^^ c

def toggleE (k : Nat) (v : Data) (d : Bool) : Bool :=
  let (b,c) := v
  match k%8 with
  | 0 => !c
  | 1 => !d || b
  | 2 => d ^^ (b && c)
  | 3 => b==d
  | 4 => b ^^ c
  | 5 => if d then b && !c else !(b && c)
  | 6 => (b && c)==d
  | _ => false

def op (k : Nat) (v w : Data) := (w.1 ^^ toggleD k v,w.2 ^^ toggleE k v w.1)

def high (x : Row) : Data := (x (-40),x (-41))

structure State (x : Row) (k : Nat) (v w : Data) : Prop where
  pair : PairRegister.State x k v
  data : high x=w

def witness (d : Bool) : Tape := fun i => decide (i=0) && d

def addr (k : Nat) (v : Data) (d : Bool) : Fin 16 :=
  ⟨k%8/4+2*v.1.toNat+4*v.2.toNat+8*d.toNat,by
    obtain ⟨b,c⟩ := v;cases b <;> cases c <;> cases d <;> simp <;> omega⟩

def group (k : Nat) : Fin 4 := ⟨k%4,by omega⟩

private theorem loadTable : ∀ k : Fin 8, ∀ b c d : Bool, ∀j : Fin 42,
    western (attach k (b,c) (witness d)) j=
      (entry (addr k (b,c) d) (group k)).testBit j.val := by decide +kernel

private theorem highTable : ∀ k : Fin 8, ∀ b c d : Bool,
    let z := final (addr k (b,c) d) (group k)
    z.testBit 40=(d ^^ toggleD k (b,c)) ∧ z.testBit 41=toggleE k (b,c) d := by
  decide +kernel

private theorem base (k : Fin 8) (v : Data) (d : Bool) :
    delayed k v 98304 (witness d) 0=(d ^^ toggleD k v) ∧
    delayed k v 98304 (witness d) 1=toggleE k v d := by
  have h := PairRegister.loaded k v (witness d)
  have u := clear h.clock.east (p:=addr k v d) (q:=group k)
    (fun j l => loadTable k v.1 v.2 d ⟨j,l⟩)
  have e := highTable k v.1 v.2 d
  exact ⟨(u 40 (by decide)).trans e.1,(u 41 (by decide)).trans e.2⟩

private theorem free (k : Fin 8) (v : Data) (s : Tape) :
    (delayed k v 98304 s 0,delayed k v 98304 s 1)=op k v (s 0,s 1) := by
  have h := ordered k v 98304
  have g := base k v (s 0)
  have a : Arithmetic.Agree 1 s (witness (s 0)) := by
    intro j l
    rw [show j=0 by omega];rfl
  have b := h.preserve a 0 (by decide)
  have c := h _ _ 1 a
  rw [g.2,witness,show (decide (1=0) && s 0)=false from rfl,Bool.xor_false] at c
  rw [b,g.1,op]
  exact congrArg (fun w => (s 0 ^^ toggleD k v,w)) (by
    simp only
    rw [←c,Bool.xor_assoc,Bool.xor_self,Bool.xor_false])

theorem execute (k : Nat) (v : Data) (s : Tape) :
    high (frame (attach k v s) 98304)=op k v (s 0,s 1) := by
  have h : attach (k%8) v s=attach k v s := by
    funext z;unfold attach Three.compact;rw [Three.modWord]
  have e : op (k%8) v (s 0,s 1)=op k v (s 0,s 1) := by
    simp only [op,toggleD,toggleE,Nat.mod_mod]
  have z := free ⟨k%8,by omega⟩ v s
  have w (x : Row) : (contents x 0,contents x 1)=high x := rfl
  dsimp only [delayed] at z
  rw [w,h,e] at z
  exact z

theorem State.next {x : Row} {k : Nat} {v w : Data} (h : State x k v w) :
    State (frame x 98304) (k+1) (PairRegister.act k v) (op k v w) := by
  refine ⟨h.pair.next,?_⟩
  have w (x : Row) : (contents x 0,contents x 1)=high x := rfl
  rw [h.pair.rebuild,execute,w,h.data]

end Quad

end Rule30.Grid.Revisit.Visit
