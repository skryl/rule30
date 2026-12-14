import Rule30.Crossing.Feedback

/-!
Two independently initialized banks. After five ticks the low
output of the right bank crosses into the left bank's high cell.
A further read combines that cell with the left bank's own data.
Each of the three writes can be changed separately.
-/
namespace Rule30.PhaseReader.Memory.Route.Transfer
open Packet Plan.Packed Routing Strip
open Cycle (Phase Mark Ready)

def loader : Op := ⟨31,36,0x990278da9,0⟩
def raw (u x : Bool) := 0x117666 + u.toNat + 256*x.toNat
def Start (z : Row) (u x : Bool) := loader.Present z ∧ Has z 0 21 (raw u x)
def change (z : Row) (i : Int) (b : Bool) : Row :=
  fun j => z j ^^ (decide (j=i) && b)
def first (z : Row) := front z 5
def second (z : Row) (a : Bool) := front (change (first z) 8 a) 3
def third (z : Row) (a b : Bool) := front (change (second z a) 4 b) 3
def last (z : Row) (a b c : Bool) :=
  atSite (front (change (third z a b) 0 c) 20) (-36)

def select (u x a b c : Bool) := u || (x ^^ a ^^ b ^^ c)
def mark (v : Bool) := if v then Phase.a else Phase.b
def flip (n i : Nat) (b : Bool) := n ^^^ (b.toNat <<< i)

private def input (u x : Bool) := join 1 36 loader.bits (raw u x)
private def r5 (u x : Bool) := evolve (input u x) 5
private def r8 (u x a : Bool) := evolve (flip (r5 u x) 44 a) 3
private def r11 (u x a b : Bool) := evolve (flip (r8 u x a) 40 b) 3
private def width (x a : Bool) := if x || a then 41 else 42
private def key (u x a b c : Bool) := u.toNat+2*x.toNat+4*a.toNat+8*b.toNat+16*c.toNat
private def trail (i : Nat) : List Bool :=
  if i == 5 then [true, false, true, true, true, true, true, false] else
  if i == 7 then [false, true, true, true, true, true, true, false] else
  if i == 10 then [false, true, true, true, false, true, true, true] else
  if i == 14 then [true, false, true, true, true, false, true, true] else
  if i == 18 then [true, false, false, true, true, true, true, true] else
  if i == 23 then [false, true, true, true, true, true, false, true] else
  if i == 27 then [false, true, true, false, true, true, true, true] else
  if i == 30 then [true, true, true, false, true, true, false, true] else
  if i == 9 || i == 29 then [true, true, true, true, true, true, false, false] else
  if i == 2 || i == 19 || i == 20 then [false, true, false, true, true, true, true, true] else
  if i == 8 || i == 17 || i == 21 then [false, true, true, true, true, false, true, true] else
  if i == 3 || i == 15 || i == 22 || i == 31 then [true, false, true, true, true, true, false, true] else
  [false, false, true, true, true, true, true, true]

variable {z : Row} {u x : Bool}

private theorem alter {n w i : Nat} (h : Has z (-36) n w) (b : Bool) :
    Has (change z (-36+i) b) (-36) n (flip w i b) := by
  intro j hi
  rw [flip,Nat.testBit_xor,h _ hi,change]
  have e : (-36+(j:Int)= -36+i) ↔ j=i := by omega
  cases b <;> simp [e,Nat.one_shiftLeft,Nat.testBit_two_pow,eq_comm]

private theorem five (h : Start z u x) :
    Has (first z) (-36) 50 (r5 u x) := by
  have p : Has z (-36) (36+21) (input u x) := Has.append h.1 (by
    rw [show -(36:Int)+↑(36:Nat)=0 by decide];exact h.2)
  exact (sound p (bs:=[false,true,false]) (by cases u <;> cases x <;> decide +kernel)).1

private theorem eight (h : Start z u x) (a : Bool) :
    Has (second z a) (-36) 45 (r8 u x a) := by
  exact (sound (alter (i:=44) (five h) a) (bs:=[true])
    (by cases u <;> cases x <;> cases a <;> decide +kernel)).1

private theorem eleven (h : Start z u x) (a b : Bool) :
    Has (third z a b) (-36) (width x a) (r11 u x a b) := by
  exact (sound (alter (i:=40) (eight h a) b) (bs:=[true])
    (by cases u <;> cases x <;> cases a <;> cases b <;> decide +kernel)).1

theorem writes (h : Start z u x) (a b : Bool) :
    z 0 = u ∧ z 4 = false ∧ z 8 = x ∧ z 12 = true ∧
    first z 8 = !x ∧ second z a 4 = (!x ^^ a) ∧
    third z a b 0 = (u ^^ (!x ^^ a ^^ b)) := by
  have p := h.2 0 (by decide)
  have q := h.2 4 (by decide)
  have r := h.2 8 (by decide)
  have s := h.2 12 (by decide)
  have f := five h 44 (by decide)
  have g := eight h a 40 (by decide)
  have l := eleven h a b 36 (by cases x <;> cases a <;> decide)
  refine ⟨p.symm.trans ?_,q.symm.trans ?_,r.symm.trans ?_,s.symm.trans ?_,
    f.symm.trans ?_,g.symm.trans ?_,l.symm.trans ?_⟩ <;>
    cases u <;> cases x <;> cases a <;> cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem arrive (h : Start z u x) (a b c : Bool) :
    Mark (last z a b c) (mark (select u x a b c)) := by
  let q := mark (select u x a b c)
  have time : elapsed (trail (key u x a b c)) = 20 := by
    cases u <;> cases x <;> cases a <;> cases b <;> cases c <;> decide
  have p := (sound (w:=q.size) (z:=q.word) (alter (i:=36) (eleven h a b) c)
    (bs:=trail (key u x a b c)) (by
      unfold q;cases u <;> cases x <;> cases a <;> cases b <;> cases c <;> decide +kernel)).1
  rw [time] at p
  intro i hi
  rw [last,atSite,Int.zero_add]
  exact p i hi

end Rule30.PhaseReader.Memory.Route.Transfer
