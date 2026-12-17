import Rule30.HiddenTileRelayCode
import Rule30.HiddenBeaconWord

/-!
Two independently installed inputs in front of an arbitrary tape.
Changing A changes two cells. Changing B changes three others.
No product of the inputs is supplied to the row.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def flips (a b : Bool) := (a.toNat*3+b.toNat*0xc80) <<< 128

def pulse (a b : Bool) (i : Int) :=
  if i<0 then false else (flips a b).testBit i.toNat

def seed (w : Data) (a b : Bool) : Row :=
  fun i => braid (labels w) 0 i ^^ pulse a b i

def packed (a b : Bool) :=
  (tile false * ((2^364-1)/(2^26-1))) ^^^ flips a b

theorem stencil (a b : Bool) (i : Int) :
    pulse a b i = ((a && decide (i=128 ∨ i=129)) ^^
      (b && decide (i=135 ∨ i=138 ∨ i=139))) := by
  by_cases l : i<0
  · simp [pulse,l,show i≠128 by omega,show i≠129 by omega,show i≠135 by omega,
      show i≠138 by omega,show i≠139 by omega]
  rw [pulse,if_neg l]
  by_cases h : 140≤i
  · have e : flips a b<2^140 := by cases a <;> cases b <;> decide
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
      (Nat.pow_le_pow_right (by decide) (show 140≤i.toNat by omega)))]
    simp [show i≠128 by omega,show i≠129 by omega,show i≠135 by omega,
      show i≠138 by omega,show i≠139 by omega]
  have f : ∀ u v : Bool, ∀ j : Fin 140, (flips u v).testBit j.val =
      ((u && decide ((j.val:Int)=128 ∨ (j.val:Int)=129)) ^^
       (v && decide ((j.val:Int)=135 ∨ (j.val:Int)=138 ∨ (j.val:Int)=139))) := by
    decide +kernel
  have z := f a b ⟨i.toNat,by omega⟩
  simpa only [show (↑i.toNat:Int)=i by omega] using z

theorem untouched (w : Data) (a b : Bool) (i : Int) (h : i<128 ∨ 139<i) :
    seed w a b i=braid (labels w) 0 i := by
  simp [seed,stencil,show i≠128 by omega,show i≠129 by omega,show i≠135 by omega,
    show i≠138 by omega,show i≠139 by omega]

theorem below (w : Data) (a b : Bool) : Cold (seed w a b) 0 w 0 := by
  intro i l
  rw [untouched _ _ _ _ (by omega),braid,Int.sub_zero,braid,labels_eq,if_pos l]

theorem header (w : Data) (a b : Bool) : Strip (seed w a b) 0 364 (packed a b) := by
  have e : ∀ i : Fin 364, (tile false * ((2^364-1)/(2^26-1))).testBit i.val =
      lane false 0 i.val := by decide +kernel
  intro i l
  rw [Int.zero_add,seed,braid,labels_eq,if_neg (by omega),pulse,if_neg (by omega),
    show (i:Int).toNat=i by omega,packed,Nat.testBit_xor,e ⟨i,l⟩]

theorem plain (w : Data) (a b : Bool) (t : Nat) (j : Int) (l : j+2*t<128) :
    frame (seed w a b) t j=braid (labels w) t j := by
  rw [← idle]
  exact light_cone (fun k _ g => untouched _ _ _ _ (by omega))

theorem right (w : Data) (a b : Bool) (t : Nat) (j : Int) (h : 139<j) :
    frame (seed w a b) t j=braid (labels w) t j := by
  rw [← idle]
  exact Ruler.same (a:=140) (fun i l => untouched _ _ _ _ (by omega)) t _ (by omega)

end Rule30.HiddenSpark
