import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairDfaPath

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two fixed records remove the provisional skew. All four inputs reach distinct register labels at the same date, with the supplied continuation unchanged. The return record deposits the selected output count.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Dfa
open Link

variable {x s : Tape} {n : Nat} {i : Fin 4} {p : Bits}

def fixup : List Meter.Part := [.u0,.u2]
def input := frontWord ++ Meter.instruction fixup
def entering (i : Fin 4) := Meter.shift fixup (provisional i)
def index : Bits → Fin 4
  | (false,false) => 3
  | (false,true) => 1
  | (true,false) => 0
  | (true,true) => 2

theorem labels : ∀i : Fin 4,index (entering i)=i := by decide +kernel

theorem equalize (i : Fin 4) :
    Works (mark i) (label (entering i)) input 16 := by
  have v : ∀i : Fin 4,slow i+Meter.pulses fixup (provisional i)=16 := by decide +kernel
  rw [←v i]
  intro x s n
  exact Works.follow (collect i) (Meter.certified fixup (provisional i))

def extract (s : Tape) := header (prefixTape input (reserve 16 s))
def insert (s : Tape) := prefixTape finish (reserve 19 s)

theorem decode (hn : 2≤n) (h : Meter.State x n i.val (false,false))
    (d : drop x n=extract s) :
    Mark (steps x 234) (n+328) (label (entering i)) ∧ drop (steps x 234) (n+328)=s := by
  obtain ⟨m,e⟩ := classify (s:=prefixTape input (reserve 16 s)) hn h d
  obtain ⟨u,v⟩ := packet (equalize i) (by omega) m e
  rw [show 234=42+192 from rfl,steps_add]
  refine ⟨v,?_⟩
  have z : drop (steps x 42) (n+328)=reserve 16 s := endStock e
  have q : trace (steps (steps x 42) 192) (n+328) 192=stack 16 := u
  rw [Repeat.before,q,z,reserve,Repeat.packed]

theorem encode (hn : 2≤n) (h : Mark x n (label (outgoing i))) (d : drop x n=insert s) :
    Meter.State (steps x 228) (n+372) i.val (false,false) ∧ drop (steps x 228) (n+372)=s := by
  obtain ⟨u,v⟩ := packet (put i) hn h d
  have y : Meter.State x (n+372) (19+i.val) (false,false) := ⟨u,v⟩
  have e : trace (steps x 228) (n+372) 228=stack 19 := u.split.1
  have f : drop x (n+372)=reserve 19 s := endStock d
  exact ⟨y.delay,by rw [Repeat.before,e,f,reserve,Repeat.packed]⟩

end Dfa

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
