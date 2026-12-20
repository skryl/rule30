import Rule30.GridRevisitVisitInput

/-!
Six rays form a closed eight-state orbit for each stored bit.
Only these six rays are needed at the countdown exit to put
a selected function of the low two digits into digit two.
-/
namespace Rule30.Grid.Revisit.Visit.Logic
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}

def packed (q : Phase4) (b : Bool) : Nat :=
  match q.val with
  | 0 => if b then 0x5ba392d9abb2 else 0x18af829aa7a2
  | 1 => if b then 0x6aec96e8e4b6 else 0xa9e8862be0a6
  | 2 => if b then 0x392d9abb25ba else 0x7a218af829aa
  | _ => if b then 0xc96e8e4b66ae else 0x0a6a9e8862be

def chunk (q : Phase4) (b : Bool) (j : Nat) : Nat :=
  (packed q b >>> (6*j)) % 64

def Six (x : Tape) (m : Nat) := ∀j<6,x j=m.testBit j

theorem initial (q : Phase4) (b : Bool) :
    Six (Visit.seed q b) (chunk q b 0) := by
  have e : ∀q b,∀j : Fin 6, Visit.seed q b j=(chunk q b 0).testBit j := by decide +kernel
  exact fun j l => e q b ⟨j,l⟩

theorem Six.feed {m : Nat} (h : Six x m) (t : Trace) :
    Six (fillTrace t x) (Repeat.manyBits t m) := by
  intro j l
  rw [fillLocalMany h _ j l,Repeat.many_ok]

theorem rotate (q : Phase4) (b : Bool) (a : Nat) :
    Six (side q b a) (chunk q b (a%8)) := by
  induction a with
  | zero => exact initial q b
  | succ a ih =>
    have h := ih.feed history
    have f : ∀q b,∀j : Fin 8,
        Repeat.manyBits history (chunk q b j)%64=chunk q b ((j.val+1)%8) := by
      decide +kernel
    intro k l
    rw [←add,show stack 1=history from rfl,h _ l,
      show (a+1)%8=(a%8+1)%8 by omega,←f q b ⟨a%8,by omega⟩]
    rw [show 64=2^6 from rfl,Nat.testBit_mod_two_pow]
    simp only [decide_eq_true l,Bool.true_and]

theorem six (h : Both x n 0 q b a) :
    Six (drop x n) (chunk q b (a%8)) := by
  rw [h.2]
  exact rotate q b a

end Rule30.Grid.Revisit.Visit.Logic
