import Rule30.PentaTollSwiftWakeTurn
import Rule30.PentaTollSwiftWakeRelay

/-!
Two common eastern marks couple the burst packet's NAND and XOR to
adjacent counter digits. The mark locations are independent of both
input bits. The finite computations use only the nonnegative part of
the initial row, so they also apply to the original reflected adder.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
open Ruler Transit.Front
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def marks : Row := fun i => decide (i=12 ∨ i=16)
def seed (q b : Bool) := install q b marks
def word (q b : Bool) := Five.packet (Key.burst.addr (q,b)) ||| 2^12 ||| 2^16
def Loaded (x : Row) (q b : Bool) := ∀ j : Nat, x j=(word q b).testBit j
def address (i : Nat) : Nat := [15,13,12,10,9,7,4,3][i]?.getD 0

variable {x : Row} {q b : Bool} {r : Nat → Int}

theorem layout (q b : Bool) : Loaded (seed q b) q b := by
  intro j
  rw [seed,install,if_neg (by omega),word,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_two_pow,Nat.testBit_two_pow]
  by_cases l : (j:Int)<8
  · rw [if_pos l,decide_eq_false (by omega),decide_eq_false (by omega)]
    simp
  have a : Five.packet (Key.burst.addr (q,b))<2^8 := by cases q <;> cases b <;> decide +kernel
  have v := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
    (Nat.pow_le_pow_right (by decide : 0<2) (show 8≤j by omega)))
  rw [if_neg l,marks,v,Bool.false_or]
  simp [show (↑j:Int)=12 ↔ 12=j by omega,show (↑j:Int)=16 ↔ 16=j by omega]

theorem Loaded.empty (e : Loaded x q b) : Clear x 16 := by
  intro j l
  have a : word q b<2^17 := by cases q <;> cases b <;> decide +kernel
  rw [←Int.toNat_of_nonneg (show 0≤j by omega),e]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Loaded.bit (e : Loaded x q b) (t i : Nat) :
    Ruler.frame x t i=(evolve (word q b) t).testBit i := by
  have a : Has x 0 (i+1+2*t) (word q b) := by
    intro j _
    rw [Int.zero_add,e]
  have m := (a.after (m:=i+1) t (Nat.le_refl _)) i (by omega)
  rw [Ruler.frame,Int.add_comm]
  simpa using m.symm

private theorem table (q b : Bool) :
    ∀ i : Fin 8, ((evolve (word q b) (2^i.val) ^^^ word q b) >>> address i.val)=1 := by
  cases q <;> cases b <;> decide +kernel

private theorem delta (e : Loaded x q b) (i : Fin 8) (j : Nat) :
    (Ruler.frame x (2^i.val) (↑(address i.val+j:Nat)) ^^ x (↑(address i.val+j:Nat))) =
      (1:Nat).testBit j := by
  rw [e.bit,e,←Nat.testBit_xor,←Nat.testBit_shiftRight,table q b i]

theorem Loaded.tap (e : Loaded x q b) (i : Fin 8) :
    Rightmost (Ruler.frame x (2^i.val)) x (address i.val) := by
  constructor
  · have h := delta e i 0
    rw [Nat.add_zero] at h
    intro z
    rw [z,Bool.xor_self] at h
    contradiction
  intro j l
  let k := (j-address i.val).toNat
  have h := delta e i k
  rw [show (↑(address i.val+k:Nat):Int)=j by unfold k;omega,
    Nat.testBit_lt_two_pow (show 1<2^k from Nat.one_lt_two_pow (by unfold k;omega))] at h
  exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ h

theorem Loaded.addresses (e : Loaded x q b) (h : Rays x 1 r) (i : Fin 8) :
    r i.val=address i.val := by
  have u := h i.val
  rw [Nat.one_mul] at u
  exact u.unique (e.tap i)

theorem register (q b : Bool) :
    ∃ r, Rays (seed q b) 1 r ∧ Rays (seed q b) 69537 r ∧
      (∀ i, (5:Int)-↑(69537*2^i:Nat)-69537≤r i ∧ r i<16) ∧
      ∀ i : Fin 8, r i.val=address i.val := by
  have e := layout q b
  obtain ⟨r,h,a⟩ := (initial q b marks).rays e.empty
  have u := unit h e.empty
  exact ⟨r,u,h,a,e.addresses u⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
