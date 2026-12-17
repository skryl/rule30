import Rule30.PentaTollSwiftWakeSplitSpread

/-!
The first thirty cells of the translated row only involve the
westernmost packet and portions of the next two to its east. The
integer recurrence below tracks these thirty actual columns without
reading or fixing the remaining initial row.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
open Clock Carrier Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 1600000

def near (w : List Inputs) (n : Int) := data w (↑w.length-n)
def start (a b : Bool) (p q : Option Inputs) (j : Nat) :=
  if j<11 then bits (some (gate a b)) (10-(↑j:Int))
  else if j<23 then bits p (22-(↑j:Int))
  else bits q (34-(↑j:Int))
def code (a b : Bool) (p q : Option Inputs) := pack (start a b p q) 30

def move (z : Nat) := (z <<< 2) ^^^ ((z <<< 1) ||| z)
def iterate (z : Nat) : Nat → Nat
  | 0 => z
  | n+1 => move (iterate z n)

def Prefix (x : Row) (z : Nat) := ∀ j : Nat,j<30 → z.testBit j=x j

variable {w : List Inputs} {a b : Bool} {z : Nat} {x : Row}

theorem western (w : List Inputs) (a b : Bool) (n : Int) (l : 0<n) :
    data (word w a b) (↑w.length-n)=near w n := by
  unfold near data
  split
  · rfl
  rw [word,List.getElem?_append_left (by omega)]

theorem prepared (w : List Inputs) (a b : Bool) :
    Prefix (row w a b) (code a b (near w 1) (near w 2)) := by
  intro j h
  rw [code,pack_bit,decide_eq_true h,Bool.true_and,start,row,base]
  split
  · rw [show -(12*↑w.length+10)+(↑j:Int)= -(12*↑w.length+(10-(↑j:Int))) by omega,
      packet _ _ _ (by omega) (by omega),entry,last]
  split
  · rw [show -(12*↑w.length+10)+(↑j:Int)= -(12*(↑w.length-1)+(22-(↑j:Int))) by omega,
      packet _ _ _ (by omega) (by omega),western _ _ _ 1 (by decide)]
  rw [show -(12*↑w.length+10)+(↑j:Int)= -(12*(↑w.length-2)+(34-(↑j:Int))) by omega,
    packet _ _ _ (by omega) (by omega),western _ _ _ 2 (by decide)]

theorem stepPrefix (h : Root x) (g : Prefix x z) : Prefix (ray x 1) (move z) := by
  intro j l
  have e (d : Nat) : (z <<< d).testBit j=x ((↑j:Int)-↑d) := by
    rw [Nat.testBit_shiftLeft]
    by_cases a : d≤j
    · simp [a,g _ (show j-d<30 by omega),Int.ofNat_sub a]
    simp [a,h.blank _ (show (↑j:Int)-↑d<0 by omega)]
  rw [move,Nat.testBit_xor,Nat.testBit_or,e,e,g _ l,
    show ray x 1 j=localRule (x (j-2)) (x (j-1)) (x j) by
      simpa [ray,run,step] using Carrier.advance x 0 j]
  rfl

theorem follows (h : Root x) (g : Prefix x z) (t : Nat) :
    Prefix (ray x t) (iterate z t) := by
  induction t with
  | zero => simpa [iterate,ray,run] using g
  | succ t ih => rw [iterate,Carrier.add];exact stepPrefix (h.after t) ih

theorem truncate (h : Prefix x z) : Prefix x (z%2^30) := by
  intro j l
  rw [Nat.testBit_mod_two_pow,h _ l]
  simp [l]

theorem matchPrefix {y : Row} (a : Root x) (b : Root y) (h : Prefix x z)
    (g : Prefix y z) : Agree 29 x y := by
  intro j r
  by_cases n : j<0
  · rw [a.blank _ n,b.blank _ n]
  have e := (h j.toNat (by omega)).symm.trans (g j.toNat (by omega))
  rwa [Int.toNat_of_nonneg (by omega)] at e

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
