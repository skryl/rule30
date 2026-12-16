import Std

/-! Read physical indices from the low bit upward. Reversing k bits
makes this the most-significant-first scan of the logical value. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Index
set_option Elab.async false

def reverse : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => reverse k (x/2)+2^k*(x%2)

abbrev DFA := Bool × Bool

def init : DFA := (true,false)

def feed (a : DFA) (b c : Bool) : DFA :=
  (a.1 && (b == c), (a.1 && !b && c) || (a.2 && b && !c))

def accept (a : DFA) := a.2

def run (x j : Nat) : Nat → DFA
  | 0 => init
  | d+1 => feed (run x j d) (x.testBit d) (j.testBit d)

end Rule30.DoubleRelay.Bobbin.Weave.Index
