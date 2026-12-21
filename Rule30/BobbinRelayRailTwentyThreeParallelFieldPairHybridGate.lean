import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairHybrid
import Rule30.BobbinLogicTailPrimeFingerProgram

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Four balanced control instructions without clearing the live pulse count.
The short meter prefix compensates all label-dependent delays in the
passive five-state programs and the two bridges.
-/

namespace Field.Pair.Hybrid
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Prime

variable {x y s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace} {p q : Bits}

open Prime.Finger

def trim : Gate → Meter.Key
  | .read  => ⟨true, fun | (true,true) => 1 | (false,true) => 2 | (false,false) => 1 | _ => 0⟩
  | .turn  => ⟨false,fun | (false,false) => 2 | _ => 0⟩
  | .cycle => ⟨false,fun | (true,true) => 1 | (false,true) => 1 | (false,false) => 0 | _ => 2⟩
  | .merge => ⟨true, fun p => if p.2 then 1 else 2⟩

def commands : Gate → List Prime.Finger.Part
  | .read  => [.x,.old true,.z,.x,.set true,.x,.z,.x]
  | .turn  => [.x,.old true,.z,.x,.z,.set true,.x,.x]
  | .cycle => [.x,.x,.x,.set false,.x,.old false,.z,.z]
  | .merge => [.x,.old false,.set false,.x,.x,.z,.x,.z]

def early (g : Gate) (p : Bits) := enter ((trim g).move p)
def late (g : Gate) (p : Bits) := Prime.Finger.apply (commands g) (early g p)
def middle (g : Gate) : List Tile := (commands g).flatMap Prime.Finger.word
def stock (g : Gate) (s : Tape) :=
  prefixTape (trim g).word (Prime.tape front (Prime.tape (middle g) (Prime.tape rear s)))

theorem route (g : Gate) (p : Bits) :
    leave (late g p)=g.update p ∧
    (trim g).gain p+extra ((trim g).move p)+Prime.Finger.delay (commands g) (early g p)+
      release (late g p)=626 := by
  obtain ⟨u,v⟩ := p
  cases g <;> cases u <;> cases v <;> decide +kernel

theorem widthMiddle (g : Gate) : Prime.span (middle g)=8484 := by
  cases g <;> decide +kernel

theorem meter (a : Meter.Key) (p : Bits) :
    Trio.Panel (label p) (label (a.move p)) (prefixTape a.word) 1854 (a.gain p) := by
  rw [←a.footprint]
  refine ⟨fun _ _ => shiftStock _ _ _,?_,?_,?_⟩
  · intro s
    funext j
    exact Field.late _ _ _
  · intro x s n i h d
    exact Field.across h d
  intro x s n hn h d
  exact Field.packet (a.action p) hn h d

theorem gate (g : Gate) (p : Bits) :
    Trio.Panel (label p) (label (g.update p)) (stock g) 10734 626 := by
  have a := (meter (trim g) p).follow (arrive ((trim g).move p))
  have b := Prime.Finger.compose (commands g) (early g p)
  rw [←middle,widthMiddle] at b
  have c := (a.follow b).follow (depart (late g p))
  rw [(route g p).1,(route g p).2] at c
  exact c

end Field.Pair.Hybrid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
