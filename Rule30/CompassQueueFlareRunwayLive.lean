import Rule30.CompassQueueFlareRunwayResult

/-! A four-cell program selector on the same fixed installation.
The tape bits, launch age, marker and detector remain unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
open Fast (Top)
open Quick.Seven.Library.Steer (base)
open Pulse (Word)

def bits (s : Tape) := Runway.bits s ^^^ 0x831

def start (s : Tape) := place (bits s)

def code : Encoding where
  left := Anchor.code.left
  right := Anchor.code.right
  start _ := 0
  data w := List.ofFn fun i : Fin 79 => start (take w) ↑i.val

theorem size (s : Tape) : bits s<2^37 := by
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

theorem encoded (w : Word) : code.row w=start (take w) := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn]
  split
  · rename_i h
    simp only [start,place,h,if_true,Anchor.code,Period.read,List.get_eq_getElem,
      List.getElem_ofFn,List.length_ofFn,base]
    congr 2
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (↑(i-0).toNat:Int)=i by omega]
  rw [start,place,if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (size _) (Nat.pow_le_pow_right (by decide) (by omega)))]
  change (⟨[false],by decide⟩ : Period).read _=false
  simp [Period.read]

theorem upper (s : Tape) : Top (start s) 42 (bits s) := supply _

theorem select (s : Tape) : start s 42=true ∧ Runway.start s 42=false := by
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

theorem programCells (s : Tape) (i : Int) :
    start s i=if i=42 ∨ i=46 ∨ i=47 ∨ i=53 then !(Runway.start s i)
      else Runway.start s i := by
  unfold start Runway.start place
  by_cases l : i<42
  · simp only [if_neg (show ¬(i=42 ∨ i=46 ∨ i=47 ∨ i=53) by omega),if_pos l]
  simp only [if_neg (show ¬i<0 by omega),if_neg l,bits,Nat.testBit_xor]
  have g : (0x831:Nat).testBit (i-42).toNat=decide (i=42 ∨ i=46 ∨ i=47 ∨ i=53) := by
    have e : ∀ k : Fin 12,(0x831:Nat).testBit k.val=decide
        (k.val=0 ∨ k.val=4 ∨ k.val=5 ∨ k.val=11) := by decide +kernel
    by_cases h : (i-42).toNat<12
    · have x := e ⟨(i-42).toNat,h⟩
      simp only at x
      rw [x]
      apply decide_eq_decide.mpr
      constructor <;> intro h <;> rcases h with h|h|h|h <;> omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x831<2^12 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))),decide_eq_false (by omega)]
  rw [g]
  split <;> rename_i h
  · rw [decide_eq_true h,Bool.xor_true]
  rw [decide_eq_false h,Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
