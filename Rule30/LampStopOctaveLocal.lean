import Rule30.LampStopOctaveTable

/- Each transposition and directed merge has a fifteen-operation implementation. -/
namespace Rule30.LampStop.Octave

def decode : Nat → Nat → List Op
  | 0,_ => []
  | n+1,k => opcode (k%16)::decode n (k/16)

def swap (a b : Fin 8) := decode 15 (swapTable >>> (60*(8*a.val+b.val)))
def merge (a b : Fin 8) := decode 15 (mergeTable >>> (60*(8*a.val+b.val)))

def exchange (a b i : Fin 8) := if i=a then b else if i=b then a else i

set_option maxHeartbeats 32000000 in
theorem swap_correct : ∀a b i,execute (swap a b) i=exchange a b i := by
  decide +kernel

set_option maxHeartbeats 32000000 in
theorem merge_correct : ∀a b i,execute (merge a b) i=(if i=a then b else i) := by
  decide +kernel

theorem exchange_twice : ∀a b i,exchange a b (exchange a b i)=i := by
  decide +kernel

end Rule30.LampStop.Octave
