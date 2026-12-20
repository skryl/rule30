import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAlignedTest

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Preparing an inverse time shift over a finite record still leaves a literal prefix. Its outgoing shift is determined by walking the incoming history across the record.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Aligned
open Field.Crystal

def preimage (w : Tape → Tape) (n : Nat) (u : Trace) (s : Tape) :=
  Repeat.unscan u (w (fillTrace (walk u (w empty) n) s))

theorem fixedInverse (h : Prefix w n) (u : Trace) : Prefix (preimage w n u) n := by
  constructor
  · intro s
    rw [preimage,Race.Guard.Stable.after,Profile.cover (h.same _ empty) _,h.endAt,Repeat.unpacked]
  intro s t j l
  exact Zero.Cycle.undo (h.same _ _) u j l

theorem stageInverse (w : Tape → Tape) (n : Nat) (u : Trace) (s : Tape) :
    Repeat.unscan u (w s)=preimage w n u (Repeat.unscan (walk u (w empty) n) s) := by
  rw [preimage,Repeat.packed]

theorem consecutive (u v : Trace) (s : Tape) :
    Repeat.unscan u (Repeat.unscan v s)=Repeat.unscan (v++u) s := by
  induction v generalizing s with
  | nil => rfl
  | cons q v ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]

def short (s : Tape) := Rec.concat cell46.testBit 46 s
def post (s : Tape) := assemble clean (Project.select isZero s)
def prior := prefix48.reverse++walk (stack 5) (short empty) 46

def raw (s : Tape) :=
  assemble route (preimage short 46 (stack 5) (preimage post 534 prior s))

theorem rawSize : Prefix raw 676 := by
  have p : Prefix post 534 := (append clean).thenDo (Project.prefixSize isZero)
  have q : Prefix short 46 := fixed cell46.testBit 46
  exact (append route).thenDo ((fixedInverse q (stack 5)).thenDo (fixedInverse p prior))

theorem flatten (s : Tape) :
    load isZero s=raw (Repeat.unscan (walk prior (post empty) 534) (reserve 29 s)) := by
  change assemble route (Repeat.unscan (stack 5) (short
    (Repeat.unscan prefix48.reverse (post (reserve 29 s)))))=_
  rw [stageInverse short 46,consecutive,stageInverse post 534]
  rfl

end Aligned

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
