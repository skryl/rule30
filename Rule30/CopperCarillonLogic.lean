import Rule30.CopperPealEdit
import Rule30.DoubleRelayBobbinTrackLatchGaps

/-! A stationary listener with one operation per input command and only four live states. The three decisions of a trial arrive in chronological order. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

abbrev Stream := Nat → Bool

inductive Token where
  | clear | first | second | hot
  deriving DecidableEq, Repr

open Token

def pair : Token → Twin.Bits
  | clear => (true,true)
  | first => (false,false)
  | second => (true,false)
  | hot => (false,true)

def token : Twin.Bits → Token
  | (false,false) => clear
  | (false,true) => first
  | (true,false) => hot
  | (true,true) => second

def beginAt (a : Bool) (r : Token) := if a then hot else if r=hot then clear else r

def exchange : Token → Token
  | hot => clear
  | clear => hot
  | r => r

def retain (b : Bool) : Token → Token
  | hot => clear
  | first => if b then hot else clear
  | second => second
  | clear => first

def rotate : Token → Token
  | hot => first
  | first => hot
  | r => r

def announce (c : Bool) : Token → Token
  | hot => first
  | first => second
  | second => if c then hot else clear
  | clear => clear

def reset : Token → Token
  | hot => clear
  | r => r

def act (i : Nat) (b : Bool) : Token → Token :=
  match i%8 with
  | 0 => beginAt b
  | 1 => exchange
  | 2 => retain b
  | 3 => rotate
  | 4 => announce b
  | 6 => reset
  | _ => id

def result (f : Token → Token) : Twin.Update := fun z => pair (f (token z))

def program (s : Stream) : Program := fun j => result (act j (s j))

def store (s : Stream) : Nat → Token
  | 0 => clear
  | j+1 => act j (s j) (store s j)

theorem recover (r : Token) : token (datum (pair r)).tally=r := by
  cases r <;> rfl

theorem translated (r : Token) (f : Token → Token) :
    (datum (pair r)).advance (result f)=datum (pair (f r)) := by
  rw [Register.advance,result,recover]

theorem mark (r : Token) : (datum (pair r)).a=true ↔ r=hot := by
  cases r <;> decide

def initial := datum (pair clear)
def start (s : Stream) (e : Row) := install (program s) initial e

theorem running (s : Stream) (j : Nat) :
    initial.history (program s) 0 j=datum (pair (store s j)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Register.history,Nat.zero_add,ih,program,translated,store]

end Rule30.Copper.Carillon
