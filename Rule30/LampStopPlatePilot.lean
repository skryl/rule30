import Rule30.LampStopPlateStream

/-!
An auxiliary bit is physically writable during a swap12 packet.
The site goes low twice, then reports live. Altering only this
generated cell gives the opposite trit while preserving everything
west of the register. The same test works at the terminal swap.
-/
namespace Rule30.LampStop.Plate.Pilot
open Packet TritLatch
open Shuttle.Switch (Live)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 420

def state (b : Bool) : Fin 3 := if b then 0 else 2
def seed (b : Bool) := initial false (state b)
def top (b : Bool) := evolve (seed b) 192
def cut (b : Bool) := evolve (top b) 2 ^^^ 2^44
def tail (b : Bool) := evolve (cut b) 1
def site (n : Nat) := origin n+22
def path (x : Row) (n : Nat) := Shuttle.Switch.patch x 194 (site n)

theorem enter (b : Bool) :
    check (top b) 61 342 (seed b) (Sail.widths 342 (seed b) 64)=true := by
  cases b <;> decide +kernel

theorem leave (b : Bool) :
    check (trit.state (stateBit b)) 16 55 (tail b) (Sail.widths 55 (tail b) 7)=true := by
  cases b <;> decide +kernel

theorem chart (b : Bool) : (top b).testBit 46=false ∧
    (evolve (top b) 1).testBit 45=false ∧ (evolve (top b) 2).testBit 44=b := by
  cases b <;> decide +kernel

variable {x y : Row} {b : Bool} {j : Int} {u : Commands} {s r : Fin 3}

theorem read (h : Has x j 342 (seed b)) :
    Has (run x 192) (j+192) 61 (top b) := by
  have q := h.checked (enter b)
  rw [Sail.sizes] at q
  exact q

theorem fresh (h : Has x j 342 (seed b)) :
    run x 192 (j+238)=false ∧ run x 193 (j+238)=false ∧ run x 194 (j+238)=b := by
  have q := read h
  have a := q 46 (by decide)
  have c := q.after (m:=59) 1 (by decide) 45 (by decide)
  have d := q.after (m:=57) 2 (by decide) 44 (by decide)
  obtain ⟨g,e,f⟩ := chart b
  rw [g,show j+192+↑(46:Nat)=j+238 by omega] at a
  rw [e,←run_add,show j+192+↑(1:Nat)+↑(45:Nat)=j+238 by omega] at c
  rw [f,←run_add,show j+192+↑(2:Nat)+↑(44:Nat)=j+238 by omega] at d
  exact ⟨a.symm,c.symm,d.symm⟩

theorem toggle {v : Nat} (h : Has x j 57 v) :
    Has (Shuttle.Switch.flip x (j+44)) j 57 (v ^^^ 2^44) := by
  intro k l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h k l,Shuttle.Switch.flip]
  by_cases t : k=44
  · subst k;simp
  rw [decide_eq_false (by omega),Bool.xor_false,if_neg (by omega)]

theorem alternate (h : Has x j 342 (seed b)) :
    Has (run (Shuttle.Switch.flip (run x 194) (j+238)) 22) (j+216)
      16 (trit.state (stateBit b)) := by
  have q := toggle ((read h).after (m:=57) 2 (by decide))
  rw [←run_add,show j+192+↑(2:Nat)+44=j+238 by omega] at q
  have v := (q.after (m:=55) 1 (by decide)).checked (leave b)
  rw [Sail.sizes,←run_add,
    show j+192+↑(2:Nat)+↑(1:Nat)+↑(3*7:Nat)=j+216 by omega] at v
  exact v

theorem recover (h : Live x s u) (a : Has y (origin u.length) 16 (trit.state r))
    (w : ∀i<origin u.length,y i=x i) : Live y r u := by
  obtain ⟨z,f,d⟩ := h.copy
  let alt : Row := fun i => if i<origin u.length then z i else y i
  refine ⟨?_,alt,?_,?_,?_⟩
  · intro i
    rw [w _ (by unfold origin;omega),h.control i]
  · intro i l
    rw [show alt i=if i<origin u.length then z i else y i from rfl]
    split
    · rw [w _ (by assumption),f _ l]
    rfl
  · intro i l
    rw [a i l]
    exact (if_neg (by omega)).symm
  intro k i l
  have q : trit.start (origin u.length) k+↑i<origin u.length := by
    change origin u.length-326*(↑k+1)+↑i<_
    change i<326 at l
    omega
  rw [d.tape k i l]
  exact (if_pos q).symm

end Rule30.LampStop.Plate.Pilot
