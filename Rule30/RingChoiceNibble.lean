import Rule30.RingChoiceBroadcast
import Rule30.RingPack

/-!
All sixteen four-bit words occur together in the single-cell orbit.
Read horizontally, on either diagonal, or vertically. Every orientation
uses the same four ticks and repeats after each 48-site translation.
-/
namespace Rule30.RingChoice.Nibble
open RingScan
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def stream (i : Nat) :=
  if i<448 then
    (0xd52df74f9010fab197dec9beaa78f511241a949687e7025b94a2dd1d7aa0c992e44299791baf00b399b2190f35b92e202c54891de609be7f : Nat).testBit i
  else (0xd52d7e30602d : Nat).testBit ((i-448)%48)

theorem repeats (n : Nat) : Repeats (steps stream n) (448+2*n) 48 := by
  induction n with
  | zero =>
    intro i l
    rw [steps,stream,stream,if_neg (by omega),if_neg (by omega),
      show (i+48-448)%48=(i-448)%48 by omega]
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,steps];exact ih.push

private theorem block :
    (Packed.packed stream 722 113 &&& Plan.Packed.ones 722)=1 := by decide +kernel

theorem inverse : steps stream 113=spike := by
  have eq (i : Nat) (h : i<722) : steps stream 113 i=spike i := by
    have g := congrArg (fun q : Nat => q.testBit i) block
    dsimp only at g
    rw [Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true h,Bool.and_true,
      Packed.fast _ _ _ _ h] at g
    rw [g,spike]
    rw [show (1:Nat)=2^0 from rfl,Nat.testBit_two_pow]
    simp [eq_comm]
  funext i
  by_cases h : i<674
  · exact eq i (by omega)
  let j := 674+(i-674)%48
  have u : 674≤j ∧ j<722 := by unfold j;omega
  have v : j+48*((i-674)/48)=i := by unfold j;omega
  rw [←v,(repeats 113).multiple _ _ u.1,eq _ u.2,spike,spike,
    decide_eq_false (by omega),decide_eq_false (by omega)]

/-- Lane 0 goes west in one row. Lanes 1, 2, 3 follow successive
ticks with speeds +1, 0, −1 respectively. -/
def dt (lane : Fin 4) (j : Fin 4) := if lane.val=0 then 0 else j.val
def dr (lane : Fin 4) (j : Fin 4) := if lane.val=0 then j.val else (lane.val-1)*j.val
def pos (lane : Fin 4) (w : Fin 16) : Nat := (match lane.val with
  | 0 => [6,10,38,11,4,31,1,24,5,37,3,0,13,2,28,25]
  | 1 => [12,10,9,8,41,6,1,31,30,0,2,42,40,25,20,13]
  | 2 => [9,4,1,7,38,39,6,12,27,13,2,25,37,5,0,3]
  | _ => [6,7,45,1,41,11,31,4,3,25,28,0,21,2,14,5])[w.val]!

theorem offsets : ∀ l : Fin 4, ∀ w : Fin 16, ∀ j : Fin 4,
    dt l j<4 ∧ dr l j≤6 ∧ pos l w<48 ∧
      steps stream (dt l j) (496+pos l w+dr l j)=w.val.testBit (3-j.val) := by
  decide +kernel

def start (d : Nat) := date d 113
def index (l : Fin 4) (w : Fin 16) (r : Nat) := 496+pos l w+48*r

theorem raw (l : Fin 4) (w : Fin 16) (j : Fin 4) (r d : Nat) (h : 550+48*r≤d) :
    signal (row spike) (index l w r+dr l j) (start d+dt l j)=w.val.testBit (3-j.val) := by
  obtain ⟨p,q,z,v⟩ := offsets l w j
  have a := Nat.lt_two_pow_self (n:=d)
  have o := observe spike d (113-dt l j) (index l w r+dr l j)
    (by omega) (by unfold index;omega)
  have b : spike=steps (steps stream (dt l j)) (113-dt l j) := by
    rw [←steps_add,Nat.add_sub_of_le (by omega),inverse]
  rw [b,reverse_cancel,←b] at o
  rw [show start d+dt l j=date d (113-dt l j) by unfold start date;omega]
  rw [atTime,Cascade.frame,Int.zero_add] at o
  rw [signal,o,show index l w r+dr l j=496+pos l w+dr l j+48*r by unfold index;omega,
    (repeats _).multiple _ _ (by omega),v]

theorem vertical (w : Fin 16) (r d : Nat) (h : 550+48*r≤d) :
    ∀ j : Fin 4, run (row spike) (start d+j.val)
      (↑(start d)-↑(index 2 w r))=w.val.testBit (3-j.val) := by
  intro j
  have f := raw 2 w j r d h
  have a : dt 2 j=j.val ∧ dr 2 j=j.val := by clear f;revert j;decide
  rw [signal,a.1,a.2,show ↑(start d+j.val)-↑(index 2 w r+j.val)=
    (↑(start d)-↑(index 2 w r):Int) by omega] at f
  exact f

end Rule30.RingChoice.Nibble
