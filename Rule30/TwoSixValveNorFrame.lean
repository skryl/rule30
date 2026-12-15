import Rule30.TwoSixValveNorLayer
import Rule30.TwoRayROM

/-!
One vector contains the entire program, a unary instruction
pointer, a halt bit, then little-endian three-bit base-six digits.
The layout depends only on two lengths, never on the payload.
-/
namespace Rule30.Two.Six.Valve.Nor.Register
open Arithmetic (Tape)
open Ray (Table Label)
open Log (Entry)
variable {m i n k : Nat} {p : Table m} {a : Entry m}

def alarm (m : Nat) := Ray.ROM.length m + m
def start (m : Nat) := alarm m+1
def size (m n : Nat) := start m+3*n

def frame (p : Table m) (q : Label m) (d : Word) : Tape := fun i =>
  if i<Ray.ROM.length m then Ray.ROM.bits p i
  else if i<alarm m then decide (i-Ray.ROM.length m=q.val)
  else if i=alarm m then Ray.done (p q)
  else (d ((i-start m)/3)).testBit ((i-start m)%3)

def record (p : Table m) (a : Entry m) := frame p a.1 (data a.2)

theorem rom (p : Table m) (a : Entry m) (l : i<Ray.ROM.length m) :
    record p a i=Ray.ROM.bits p i := by rw [record,frame,if_pos l]

theorem pointer (p : Table m) (a : Entry m) (l : i<m) :
    record p a (Ray.ROM.length m+i)=decide (i=a.1.val) := by
  rw [record,frame,if_neg (by omega),if_pos (by unfold alarm;omega),Nat.add_sub_cancel_left]

theorem halted (p : Table m) (a : Entry m) :
    record p a (alarm m)=true ↔ p a.1=.halt := by
  rw [record,frame,if_neg (by unfold alarm;omega),if_neg (by omega),if_pos rfl]
  cases p a.1 <;> simp [Ray.done]

theorem placed (p : Table m) (a : Entry m) (n : Nat) (l : k<3) :
    record p a (start m+3*n+k)=(data a.2 n).testBit k := by
  have x : start m=Ray.ROM.length m+m+1 := rfl
  rw [record,frame,if_neg (by omega),if_neg (by unfold alarm;omega),
    if_neg (by unfold alarm;omega),show start m+3*n+k-start m=3*n+k by omega,
    Nat.mul_add_div (by decide : 0<3),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem past (p : Table m) (a : Entry m) (l : size m a.2.length≤i) :
    record p a i=false := by
  have x : start m=Ray.ROM.length m+m+1 := rfl
  unfold size at l
  have e : a.2.length ≤ (i-start m)/3 := by omega
  rw [record,frame,if_neg (by omega),if_neg (by unfold alarm;omega),
    if_neg (by unfold alarm;omega)]
  simp [data,List.getElem?_eq_none e]

theorem clipped (p : Table m) (a : Entry m) :
    clip (size m a.2.length) (record p a)=record p a := by
  funext i
  unfold clip
  split
  · rfl
  exact (past p a (by omega)).symm

def read (t : Tape) (i : Nat) := Log.triple (t i) (t (i+1)) (t (i+2))

theorem triple {t : Tape} (p : Table m) (a : Entry m) (n i : Nat) (g : Allowed a.2)
    (e : ∀ k, k<3 → t (i+k)=record p a (start m+3*n+k)) : read t i=data a.2 n := by
  have h (k : Nat) (l : k<3) := (e k l).trans (placed p a n l)
  have u := g n
  unfold read
  rw [show t i=_ from h 0 (by decide),h 1 (by decide),h 2 (by decide)]
  exact Log.decode _ (by omega)

end Rule30.Two.Six.Valve.Nor.Register
