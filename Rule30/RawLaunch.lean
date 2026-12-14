import Rule30.ReturnLoop

/-!
Four adjacent ordinary input cells. Ten steps compute their conjunction
in the right-moving code. The turn negates this physical result, leaving
a NAND in the return register. The controller is independent of all four
bits and the right tail after thirteen cells is unrestricted.
-/
namespace Rule30.RawLaunch
open Motion Reflect Center Center.Cycle Center.Reverse

def launch := words 10 700 0
def pad : List Bool := [false,true]
def left (y : Tape) := code (place (ReturnMemory.reverseAt y) pad) launch

def payload (v : Fin 16) := 5128+16*v.val
def value (v : Fin 16) := decide (v.val≠15)

structure Ready (x : Row) (j : Int) (v : Fin 16) (y : Tape) : Prop where
  program : Left x (j+10) (left y)
  data : word x (j+11) 13=payload v

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem check : ∀ v : Fin 16,
    (scan 13 (pins (ReturnMemory.outgoing (decide (v.val=15))) pad) launch).testBit
      (payload v)=true := by decide +kernel

variable {x : Row} {j : Int} {v : Fin 16} {y : Tape}

theorem Ready.bit (h : Ready x j v y) (i : Nat) (hi : i<4) :
    x (j+15+i)=v.val.testBit i := by
  have e : ∀ w : Fin 16, ∀ k : Fin 4,
      (payload w).testBit (4+k.val)=w.val.testBit k.val := by decide +kernel
  have a := e v ⟨i,hi⟩
  rw [←h.data,word_bit _ _ (by omega : 4+i<13),
    show j+11+↑(4+i:Nat)=j+15+i by omega] at a
  exact a

theorem Ready.fired (h : Ready x j v y) :
    Left (run x 10) (j+8) (ReturnMemory.reverseAt y) ∧
    ReturnMemory.Out (run x 10) (j+8) (decide (v.val=15)) := by
  have m : Member x (j+10) 13
      (scan 13 (pins (ReturnMemory.outgoing (decide (v.val=15))) pad) launch) := by
    rw [Member,show j+10+1=j+11 by omega,h.data]
    exact check v
  obtain ⟨p,q⟩ := h.program.execute (by decide : 0<13) m
  have e := p.attach q
  rw [show j+10-↑pad.length=j+8 by change j+10-↑(2:Nat)=j+8;omega] at e
  exact e

theorem Ready.loaded (h : Ready x j v y) : Live (run x 30) j (value v) y := by
  have e := h.fired.2.bend h.fired.1
  rw [←run_add,Int.add_sub_cancel] at e
  unfold value
  rw [show decide (v.val≠15)=(!decide (v.val=15)) by simp]
  exact ⟨e.1,e.2⟩

def row (j : Int) (y : Tape) (v : Fin 16) : Row := fun i =>
  if i≤j+10 then left y (j+10-i).toNat
  else if i≤j+23 then (payload v).testBit (i-(j+11)).toNat else false

theorem prepared (j : Int) (y : Tape) (v : Fin 16) : Ready (row j y v) j v y := by
  constructor
  · intro i
    rw [row,if_pos (by omega : j+10-↑i≤j+10)]
    congr 1
    omega
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases small : k<13
  · rw [word_bit _ _ small,row,if_neg (by omega : ¬j+11+↑k≤j+10),
      if_pos (by omega : j+11+↑k≤j+23)]
    congr 1
    omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt small)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) e),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by unfold payload;omega) e)]

theorem independent (j : Int) (y : Tape) (v w : Fin 16) (i : Int)
    (hi : i<j+15 ∨ j+18<i) : row j y v i=row j y w i := by
  simp only [row]
  split
  · rfl
  split
  · have e : ∀ s t : Fin 16, ∀ k : Fin 13, k.val<4 ∨ 7<k.val →
        (payload s).testBit k.val=(payload t).testBit k.val := by decide +kernel
    exact e v w ⟨(i-(j+11)).toNat,by omega⟩ (by dsimp;omega)
  rfl

theorem computes (h : Ready x j v y) :
    run x 30 (j+1)=(!(x (j+15) && x (j+16) && x (j+17) && x (j+18))) := by
  rw [h.loaded.read]
  have e : ∀ u : Fin 16,
      value u=(!(u.val.testBit 0 && u.val.testBit 1 && u.val.testBit 2 && u.val.testBit 3)) := by
    decide +kernel
  rw [e,←h.bit 0 (by decide),←h.bit 1 (by decide),←h.bit 2 (by decide),←h.bit 3 (by decide),
    show j+15+↑(0:Nat)=j+15 by omega,show j+15+↑(1:Nat)=j+16 by omega,
    show j+15+↑(2:Nat)=j+17 by omega,show j+15+↑(3:Nat)=j+18 by omega]

theorem repeats (u : List Cmd) (v : Fin 16) (n : Nat) :
    Live (run (row 0 (wire u) v) (30+n*Reflect.duration u)) 0
      (cycle u (value v) n) (wire u) := by
  rw [run_add]
  exact (prepared _ _ _).loaded.loop n

end Rule30.RawLaunch
