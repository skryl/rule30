import Rule30.QuickStopQueueCut
import Rule30.CompassQueueFourPath

/-! Two length flags and three raw taps. The length selects
only fixed masks. Every data location is a tap of the same
moving clock, and a current tape can be decoded at the origin
without being supplied to the reader. -/
namespace Rule30.Quick.Stop.Free.Port.Loop
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Top)

inductive Tape where
  | empty
  | single (a : Bool)
  | pair (a b : Bool)
  | triple (a b c : Bool)
deriving DecidableEq

def tape : Tape → Word
  | .empty => []
  | .single a => [a]
  | .pair a b => [a,b]
  | .triple a b c => [a,b,c]

def take : Word → Tape
  | [] => .empty
  | [a] => .single a
  | [a,b] => .pair a b
  | a::b::c::_ => .triple a b c

theorem short {w : Word} (l : w.length≤3) : tape (take w)=w := by
  match w with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | _::_::_::_::_ => simp at l

def third (a b : Bool) := if a then (if b then 25 else 21) else 27

def firstPair (a b : Bool) :=
  0x1c1768ec78 ||| (a.toNat <<< 33) ||| (b.toNat <<< 30)

def word : Tape → Nat
  | .empty => firstPair false false ^^^ 0x20000
  | .single a => firstPair a false ^^^ 0x20000 ^^^ 0x84433
  | .pair a b => firstPair a b
  | .triple a b c => firstPair a b ^^^ 0x84433 ^^^ ((a ^^ c).toNat <<< third a b)

def strip := 0x386a8e1a5a8e
def load (s : Tape) := strip ||| (word s <<< 48)
def start (s : Tape) := seedRow (load s)

def code : Encoding where
  left := Port.code.left
  right := Port.code.right
  start _ := -4
  data w := List.ofFn fun i : Fin 90 => start (take w) (-4+↑i.val)

def decode (x : Row) : Tape :=
  let a := x 82
  let b := x 79
  if x 66 then
    if x 49 then .single a else .empty
  else if x 49 then .triple a b (x (49+↑(third a b))) else .pair a b

variable (s : Tape)

theorem size : load s<2^85 ∧ word s<2^37 := by
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide
  | triple a b c => cases a <;> cases b <;> cases c <;> decide

theorem ready : Primed (start s) := by
  apply init
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide
  | triple a b c => cases a <;> cases b <;> cases c <;> decide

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
  have l : (code.data w).length=90 := by rw [code,List.length_ofFn]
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

theorem upper : Top (start s) 49 (word s) := by
  intro i
  rw [show (49:Int)+↑i=1+↑(48+i:Nat) by omega,start,seedRow,Decade.east,load,
    Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : strip<2^48)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]

theorem initial : decode (start s)=s := by
  cases s with
  | empty => decide +kernel
  | single a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel
  | triple a b c => cases a <;> cases b <;> cases c <;> decide +kernel

theorem literal (a b c : Bool) :
    start (.single a) 82=a ∧
    start (.pair a b) 82=a ∧ start (.pair a b) 79=b ∧
    start (.triple a b c) 82=a ∧ start (.triple a b c) 79=b ∧
    start (.triple a b c) (49+↑(third a b))=c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.Loop
