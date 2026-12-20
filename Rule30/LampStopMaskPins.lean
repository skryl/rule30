import Rule30.LampStopMask
/-!
Two adjacent packets and the register. The western packet is the
first fixed command in either classifier. The 137-tick observation
comes from one and the same position for every data and register
value. A flip gives the opposite command's output while returning
the entire neighboring packet undamaged.
-/
namespace Rule30.LampStop.Mask
open Packet TritLatch
open Shuttle.Switch (Live flip)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 730

def seed (b p : Bool) :=
  trit.prepend 0 (trit.prepend (data b) (trit.state (stateBit p)))
def near (b p : Bool) := evolve (seed b p) 135
def ink (b p : Bool) := evolve (near b p) 2
def trial (b p : Bool) := ink b p ^^^ 2^460
def flight (b p : Bool) := evolve (trial b p) 1
def target (b p : Bool) :=
  trit.prepend 0 (trit.state (trit.act (data (!b)) (stateBit p)))

def pins (a i k : Nat) (b : Bool) :=
  (a.testBit (i+k)==b) && !(a.testBit i || a.testBit (i+5) || a.testBit (i+6) ||
     a.testBit (i+40) || a.testBit (i+45) || a.testBit (i+46) || a.testBit (i+94))

theorem entry (b p : Bool) :
    check (near b p) 475 668 (seed b p) (Sail.widths 668 (seed b p) 45)=true := by
  cases b <;> cases p <;> decide +kernel

theorem release (b p : Bool) :
    check (target b p) 342 469 (flight b p) (Sail.widths 469 (flight b p) 26)=true := by
  cases b <;> cases p <;> decide +kernel

theorem writes (b p : Bool) :
    pins (ink b p) 326 134 b=true ∧ pins (ink b p) 346 120 (!b)=true := by
  cases b <;> cases p <;> decide +kernel

theorem waiting (b : Bool) : pins (trit.command (data b)) 0 74 b=true := by
  cases b <;> decide +kernel

variable {x : Row} {j : Int} {b p : Bool} {u v : Commands} {s : Fin 3} {a : Nat}

theorem packet {c : Fin 3} (h : Live x s (u++c::v)) :
    Has x (origin (u++c::v).length - 326*(↑u.length+1)) 326 (trit.command c) := by
  obtain ⟨y,f,d⟩ := h.copy
  intro i l
  rw [f _ (by rw [List.length_append,List.length_cons];unfold origin;omega)]
  have q := d.tape u.length
  rw [future,Machine.stream_append,←Nat.zero_add u.length,Machine.stream_after,Nat.zero_add] at q
  exact q i l

theorem present (h : Live x (stateBit p) (data b::0::u)) :
    Has x (origin (u.length+2)-652) 668 (seed b p) := by
  have a : Has x (origin (u.length+2)-652) 326 (trit.command 0) :=
    packet (u:=[data b]) (v:=u) h
  have q : Has x (origin (u.length+2)-326) 326 (trit.command (data b)) :=
    packet (u:=[]) (v:=0::u) h
  have v := q.append (m:=16) (b:=trit.state (stateBit p)) (by
    rw [show origin (u.length+2)-326+↑(326:Nat)=origin (u.length+2) by omega]
    exact h.reg)
  exact a.append (m:=342) (b:=trit.prepend (data b) (trit.state (stateBit p))) (by
    rw [show origin (u.length+2)-652+↑(326:Nat)=origin (u.length+2)-326 by omega]
    exact v)

theorem mark (h : Has x j 668 (seed b p)) :
    Has (run x 137) (j+137) 471 (ink b p) := by
  have q := h.checked (entry b p)
  rw [Sail.sizes] at q
  have a := q.after (m:=471) 2 (by decide)
  rw [←run_add,show j+↑(3*45:Nat)+↑(2:Nat)=j+137 by omega] at a
  exact a

theorem toggle (h : Has x j 471 a) :
    Has (flip x (j+460)) j 471 (a ^^^ 2^460) := by
  intro k l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h k l,Shuttle.Switch.flip]
  by_cases t : k=460
  · subst k;simp
  rw [decide_eq_false (by omega),Bool.xor_false,if_neg (by omega)]

theorem switched (h : Has x j 668 (seed b p)) :
    Has (run (flip (run x 137) (j+597)) 79) (j+216) 342 (target b p) := by
  have q := toggle (mark h)
  rw [show j+137+460=j+597 by omega] at q
  have a := (q.after (m:=469) 1 (by decide)).checked (release b p)
  rw [Sail.sizes,←run_add,show j+137+↑(1:Nat)+↑(3*26:Nat)=j+216 by omega] at a
  exact a

end Rule30.LampStop.Mask
