import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverRun
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveWash
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Group a switch followed by two fixed switches. The two fixed bits align the total latency to 58 full pulses. Every triple differs only at its first cell, and every suffix can be prepared independently of the entering state.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

def update (b : Bool) (j : Digit) := change true (change false (change b j))
def triple (b : Bool) (s : Tape) := load b (load false (load true s))

theorem tripleRun (hn : 2≤n) (h : LiveState x n j) (d : drop x n=triple b s) :
    LiveState (steps x 696) (n+1062) (update b j) ∧ drop (steps x 696) (n+1062)=s := by
  rw [triple] at d
  obtain ⟨m,e⟩ := run hn h d
  obtain ⟨u,g⟩ := run (by omega) m e
  have y := run (by omega) u g
  rw [←steps_add,←steps_add] at y
  exact y

theorem triplePin (b : Bool) (s : Tape) (i : Nat) :
    triple b s i=if i=0 then b else triple false s i := one b _ i

theorem profile (b : Bool) (s : Tape) :
    ∃u : Trace,u.length=696 ∧ drop (triple b s) 1062=Repeat.unscan u s := by
  let x := Machine.Fixed.supply 0 false (triple b s)
  obtain ⟨h,d⟩ := Machine.Fixed.start 0 false (triple b s)
  have p : LiveState x 16 2 := ⟨h.pulses,h.mark⟩
  have f := (tripleRun (by decide) p d).2
  let u := trace (steps x 696) (16+1062) 696
  refine ⟨u,size _ _ _,?_⟩
  rw [Repeat.before,Rec.split,d] at f
  exact (Repeat.unpacked u (drop (triple b s) 1062)).symm.trans (congrArg (Repeat.unscan u) f)

variable {v : Tape} {k : Nat}

theorem unscanAgree (e : ∀i<k,s i=v i) (u : Trace) :
    ∀i<k,Repeat.unscan u s i=Repeat.unscan u v i := by
  induction u generalizing s v with
  | nil => exact e
  | cons p t ih => exact ih (Rec.same e p)

theorem beforeTape (e : ∀i<k,s i=v i) (w : List Bool) :
    ∀i<width w+k,prefixTape w s i=prefixTape w v i := by
  intro i r
  by_cases h : i<width w
  · exact Field.early _ _ _ _ h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : width w≤i)
  rw [Field.late,Field.late,e _ (by omega)]

theorem beforeSlot (e : ∀i<k,s i=v i) (b : Bool) :
    ∀i<354+k,load b s i=load b v i := by
  have g := unscanAgree (beforeTape (unscanAgree e (stack 13)) body) lead
  intro i l
  rw [load,load,head,head,Rec.concat,Rec.concat]
  split
  · rfl
  apply g
  rw [show width body=236 from rfl]
  omega

theorem beforeTriple (e : ∀i<k,s i=v i) (b : Bool) :
    ∀i<1062+k,triple b s i=triple b v i := by
  rw [show 1062+k=354+(354+(354+k)) by omega]
  exact beforeSlot (beforeSlot (beforeSlot e true) false) b

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
