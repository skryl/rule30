import Rule30.ForwardLoomOctetPeriod

/-! Any binary Boolean truth table at a fixed offset from the oldest
pin. The first operand is seven turns old, the second two turns old.
The four intervening admissions set the program. The newest two
admissions are unrestricted. The sample time depends on the operation. -/
namespace Rule30.ForwardLoom.Octet
open Packet (evolve)

abbrev Opcode := Fin 16
def opcode (o : Opcode) (a f : Bool) := o.val.testBit (2*a.toNat+f.toNat)
def lag (o : Opcode) : Nat := [0,3,9,1,3,2,2,4,4,2,2,6,1,3,5,0][o.val]!
def control (o : Opcode) : Nat := [0,13,2,13,4,2,13,0,13,12,0,0,0,0,4,2][o.val]!
def digits (b c d e : Bool) := 8*b.toNat+4*c.toNat+2*d.toNat+e.toNat
def mode (r : Index) := digits ((history r).testBit 5) ((history r).testBit 4)
    ((history r).testBit 3) ((history r).testBit 2)
def old (r : Index) := (history r).testBit 6
def young (r : Index) := (history r).testBit 1
def selection (x : Row) (k : Nat) :=
  digits (pin x (k+1)) (pin x (k+2)) (pin x (k+3)) (pin x (k+4))
def port (k : Nat) : Int := origin k-18

set_option maxRecDepth 6000
set_option maxHeartbeats 50000000

theorem short (o : Opcode) : lag o≤9 := by decide +revert +kernel

theorem allGates : ∀r : Index, ∀b : Bool, ∀o : Opcode, mode r=control o →
    (evolve (packet r b) (lag o)).testBit (38-lag o)=opcode o (old r) (young r) := by
  decide +kernel

variable {x : Row} {r : Index} {b : Bool} {p : Program} {n k : Nat}

theorem Block.gate (h : Block x r b) (o : Opcode) (e : mode r=control o) :
    run x (lag o) 38=opcode o (old r) (young r) := by
  have l := short o
  have w := Packet.Has.after h (m:=39-lag o) (lag o) (by omega) (38-lag o) (by omega)
  rw [allGates r b o e,show (0:Int)+↑(lag o)+↑(38-lag o:Nat)=38 by omega] at w
  exact w.symm

theorem Station.fields (g : Station x p n) (h : Block (frame x (k+7)) r b) :
    mode r=selection x k ∧ old r=pin x k ∧ young r=pin x (k+5) := by
  have a (j : Nat) (l : j<7) :
      (history r).testBit j=pin x (k+(6-j)) := by
    rw [←h.read]
    have u := g.eight k ⟨j+1,by omega⟩
    change age _ (j+1)=pin x (k+(7-(j+1))) at u
    rwa [show 7-(j+1)=6-j by omega] at u
  rw [mode,old,young,selection,a 5 (by decide),a 4 (by decide),a 3 (by decide),
    a 2 (by decide),a 6 (by decide),a 1 (by decide)]
  exact ⟨rfl,rfl,rfl⟩

theorem Station.logic (g : Station x p n) (k : Nat) (o : Opcode)
    (a : selection x k=control o) :
    run x (10*k+70+lag o) (port k)=opcode o (pin x k) (pin x (k+5)) := by
  obtain ⟨r,b,h⟩ := (g.after (k+7)).block
  obtain ⟨e,u,v⟩ := g.fields h
  have w := h.gate o (e.trans a)
  rw [frame,view_run,view,←run_add,u,v,show 10*(k+7)=10*k+70 by omega,
    show origin (k+7)+38=port k by unfold port origin;omega] at w
  exact w

end Rule30.ForwardLoom.Octet
