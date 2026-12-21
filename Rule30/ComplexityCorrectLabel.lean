import Rule30.ComplexityJoinCost
import Rule30.BobbinLogicTailPrimeWeightTrigger

/-! Fixed labels can receive any prescribed number of extra pulses before
they merge. The extra pulses belong to the live count. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2048
namespace Weight.Correction
open Five (Digit Map)
variable {x s : Tape} {n i : Nat} {a : Digit}

def pieces (d : Digit → Nat) (b : Digit) := (List.replicate (d b) b)
def labels (d : Digit → Nat) := pieces d 0 ++ pieces d 1 ++ pieces d 2 ++ pieces d 3 ++ pieces d 4

theorem number (d : Digit → Nat) (a : Digit) : (labels d).count a=d a := by
  simp only [labels,List.count_append,pieces,List.count_replicate]
  match a with
  | 0 | 1 | 2 | 3 | 4 =>
    simp

def corrections : List Digit → List Tile
  | [] => []
  | b :: u => (Op.inc b).tiles ++ corrections u

theorem increase (u : List Digit) (a : Digit) :
    Trio.Panel (pattern a) (pattern a) (tape (corrections u))
      (12940*u.length) (762*u.length+u.count a) := by
  induction u with
  | nil => exact Trio.Logic.idle _
  | cons b u ih =>
    obtain ⟨g,t⟩ := (Op.inc b).timing a
    have p := Finger.compose (Op.inc b).code a
    rw [t,←Op.tiles,Op.span_tiles] at p
    simp only [Op.next,Op.width] at p
    have j := p.follow ih
    have v : tape (corrections (b::u)) = fun s =>
        tape (Op.inc b).tiles (tape (corrections u) s) := by
      funext s
      exact tape_append _ _ _
    have m : Finger.delay (Op.inc b).code a+(762*u.length+u.count a) =
        762*(b::u).length+(b::u).count a := by
      simp only [Op.sub,Op.cost,Op.add] at g
      simp only [List.count_cons,List.length_cons,Nat.mul_succ]
      by_cases k : a=b
      · subst b; simp at g ⊢;omega
      · simp [k,Ne.symm k] at g ⊢;omega
    rw [←v,m,show 12940+12940*u.length=12940*(b::u).length by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm]] at j
    exact j

def tileMap (f : Map) := SelectMap.compile (α:=Unit) .z f id

def fixedTiles (f : Map) := SelectMap.layout (fun _ => false) (tileMap f)

theorem collapse (f : Map) (a : Digit) :
    Trio.Panel (pattern a) (pattern (f a)) (tape (fixedTiles f))
      (SelectMap.width (tileMap f)) (SelectMap.charge (tileMap f)) := by
  have p := SelectMap.panel (fun _ => false) (tileMap f) a
  rw [tileMap,SelectMap.any_pair] at p
  exact p

def fields (d : Digit → Nat) (f : Map) := corrections (labels d) ++ fixedTiles f
def spanLabel (d : Digit → Nat) (f : Map) :=
  12940*(labels d).length+SelectMap.width (tileMap f)
def costLabel (d : Digit → Nat) (f : Map) :=
  762*(labels d).length+SelectMap.charge (tileMap f)

theorem labelled (d : Digit → Nat) (f : Map) (a : Digit) :
    Trio.Panel (pattern a) (pattern (f a)) (tape (fields d f))
      (spanLabel d f) (costLabel d f+d a) := by
  have g := (increase (labels d) a).follow (collapse f a)
  have u : tape (fields d f) =
      fun s => tape (corrections (labels d)) (tape (fixedTiles f) s) := by
    funext s; exact tape_append _ _ _
  rw [←u,number,Nat.add_right_comm _ (d a)] at g
  exact g

end Weight.Correction
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
