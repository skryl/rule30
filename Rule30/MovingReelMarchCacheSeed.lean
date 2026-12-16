import Rule30.MovingReelMarchCacheLoop

/-!
Both finite and looping exteriors are shared across inputs. The
finite route ends on the usual period-143 wall, even when the number
of waits or complete rounds is changed.
-/
namespace Rule30.MovingReel.March.Cache
open Drive (Command Program boot skip finite)
open Center.Reverse (word)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)

def seed (b : Bool) : Row := fun j=>if 0≤j ∧ j<13 then (port b).testBit j.toNat else false

def script (k : Nat) (op : Bool) (n : Nat) :=
  List.ofFn (fun i : Fin (n*(k+3))=>instruction k op (i.val%(k+3)))

def tape (k : Nat) (op : Bool) (n : Nat) : Program := finite (script k op n)

variable {k i n : Nat} {b op : Bool}

theorem initial (b : Bool) : word (seed b) 0 13=port b := by cases b <;> decide +kernel

theorem blank (p : Program) (b : Bool) (j : Int) (h : 13≤j) : boot p (seed b) j=false := by
  simp [boot,seed,show ¬j<0 by omega,show ¬j<13 by omega]

theorem independent (p : Program) (j : Int) (h : j≠12) :
    boot p (seed true) j=boot p (seed false) j := by
  rw [boot,boot]
  by_cases l : j<0
  · rw [if_pos l,if_pos l]
  rw [if_neg l,if_neg l,seed,seed,port,port]
  simp only [if_true,if_false,Bool.false_eq_true]
  rw [show (0x161d:Nat)=0x061d ^^^ 2^12 by decide,Nat.testBit_xor,Nat.testBit_two_pow,
    decide_eq_false (by omega : ¬12=j.toNat),Bool.xor_false]

theorem length (k n : Nat) (op : Bool) : (script k op n).length=n*(k+3) := by simp [script]

theorem tapeCycle (h : i<n) (k : Nat) (op : Bool) : Cycle (tape k op n) (i*(k+3)) k op := by
  intro j l
  have g := Nat.mul_le_mul_right (k+3) (show i+1≤n by omega)
  rw [Nat.succ_mul] at g
  have f : i*(k+3)+j<(script k op n).length := by rw [length];omega
  rw [tape,finite,List.getElem?_eq_getElem f]
  simp only [script,List.getElem_ofFn]
  rw [Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem finiteRun (b : Bool) (k : Nat) (op : Bool) (h : i≤n) :
    At (tape k op n) (boot (tape k op n) (seed b)) (i*(k+3)) 13 (port (state b op i)) := by
  induction i with
  | zero => rw [Nat.zero_mul];exact At.start (initial b) _
  | succ i ih =>
    rw [Nat.succ_mul,state]
    exact (tapeCycle h k op).resume (ih (by omega))

theorem fixed (k : Nat) (op : Bool) (n : Nat) (b : Bool) (j : Int)
    (h : j< -845*↑(n*(k+3):Nat)) : boot (tape k op n) (seed b) j=bit (252+j) := by
  apply Drive.fixed (w:=script k op n)
  · rw [length]
    exact (finiteRun b k op (Nat.le_refl n)).west
  rw [length];exact h

end Rule30.MovingReel.March.Cache
