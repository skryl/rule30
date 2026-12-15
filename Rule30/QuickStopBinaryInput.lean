import Rule30.QuickStopQueueCut
import Rule30.CompassQueueBinaryPath

/-! The symbols in 0b0c and 0b0cd are literal moving taps.
Changing the value of a variable symbol in either family
changes just that one initial cell. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Top)

inductive Tape where
  | empty
  | four (b c : Bool)
  | five (b c d : Bool)
deriving DecidableEq

def tape : Tape → Word
  | .empty => []
  | .four b c => [false,b,false,c]
  | .five b c d => [false,b,false,c,d]

def take : Word → Tape
  | [false,b,false,c] => .four b c
  | [false,b,false,c,d] => .five b c d
  | _ => .empty

theorem back (s : Tape) : take (tape s)=s := by cases s <;> rfl

def board (b c : Bool) := 0x100553be06 ||| (b.toNat <<< 32) ||| (c.toNat <<< 29)

def word : Tape → Nat
  | .empty => 0x100553be04
  | .four b c => board b c
  | .five b c d => (board b c ^^^ 0x5e4a14c) ||| (d.toNat <<< 27)

def strip := 0x995825fa1a5a8e
def load (s : Tape) := strip ||| (word s <<< 59)
def start (s : Tape) := seedRow (load s)

def code : Encoding where
  left := Port.code.left
  right := Port.code.right
  start _ := -4
  data w := List.ofFn fun i : Fin 101 => start (take w) (-4+↑i.val)

def decode (x : Row) : Tape :=
  if !x 61 then .empty else
  if x 62 then .four (x 92) (x 89) else .five (x 92) (x 89) (x 87)

variable (s : Tape)

theorem size : load s<2^96 ∧ word s<2^37 := by
  cases s with
  | empty => decide
  | four b c => cases b <;> cases c <;> decide
  | five b c d => cases b <;> cases c <;> cases d <;> decide

theorem ready : Primed (start s) := by
  apply init
  cases s with
  | empty => decide
  | four b c => cases b <;> cases c <;> decide
  | five b c d => cases b <;> cases c <;> cases d <;> decide

theorem encoded (w : Word) : code.row w=start (take w) := by
  funext i
  rw [Encoding.row]
  by_cases lo : i< -4
  · rw [if_pos (show i<code.start w from lo)]
    let j := (-4-i-1).toNat
    have h : code.left.read (code.start w-i-1).toNat=background j := by
      simp only [code,Port.code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+5:Nat) by unfold j;omega,(ready _).1]
    rfl
  rw [if_neg (show ¬i<code.start w from lo)]
  have l : (code.data w).length=101 := by rw [code,List.length_ofFn]
  have r : code.start w= -4 := rfl
  dsimp only
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -4+↑(i-(-4)).toNat=i by omega]
  next h =>
    rw [l,r] at h
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [start,seedRow,Decade.east,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (size _).1 (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact (show ∀ j,(⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem upper : Top (start s) 60 (word s) := by
  intro i
  rw [show (60:Int)+↑i=1+↑(59+i:Nat) by omega,start,seedRow,Decade.east,load,
    Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : strip<2^59)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]

theorem initial : decode (start s)=s := by
  cases s with
  | empty => decide +kernel
  | four b c => cases b <;> cases c <;> decide +kernel
  | five b c d => cases b <;> cases c <;> cases d <;> decide +kernel

theorem literal (b c d : Bool) :
    [93,92,90,89].map (start (.four b c))=tape (.four b c) ∧
    [93,92,90,89,87].map (start (.five b c d))=tape (.five b c d) := by
  cases b <;> cases c <;> cases d <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.Pairs
