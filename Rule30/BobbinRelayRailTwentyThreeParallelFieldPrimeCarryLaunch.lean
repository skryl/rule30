import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryEdit
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeTallyLayout

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048
/-!
An input projection can carry any finite weighted sum of Boolean formulas.
A short constant word corrects the program's phase, without examining any
input. The passive stock therefore tests the sixths digit of the score itself.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

open Rule30.Complexity
variable {α : Type}

namespace Input

def links : List Tile := [0,0,0,1,0,1,1]
private def hops : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨1,[],digits "200212200212212"⟩,
  ⟨1,[],digits "200202000202"⟩,
  ⟨1,[],digits "2002020001212120"⟩,
  ⟨1,[],digits "202121212201212"⟩,
  ⟨1,[],digits "200212221201220122"⟩,
  ⟨2,[],digits "212012"⟩]

theorem link : Trio.Panel (pattern 2) (pattern 2) (tape links) 116 7 :=
  verify (ts:=links) (gs:=hops) (by decide +kernel)

def blocks : Nat → List Tile
  | 0 => []
  | k+1 => links++blocks k

theorem span_blocks (k : Nat) : span (blocks k)=116*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blocks,span_append,ih,show span links=116 by rfl]
    omega

theorem chain (k : Nat) : Trio.Panel (pattern 2) (pattern 2) (tape (blocks k)) (116*k) (7*k) := by
  induction k with
  | zero => exact Trio.Logic.idle _
  | succ k ih =>
    have p : tape (blocks (k+1))=fun s => tape links (tape (blocks k) s) := by
      funext s
      exact tape_append _ _ _
    rw [p,show 116*(k+1)=116+116*k by omega,show 7*(k+1)=7+7*k by omega]
    exact link.follow ih

def pad (u : Tally.Program α) := (5*(1+Tally.fee (Tally.code u)))%12
def base (u : Tally.Program α) := 1+Tally.fee (Tally.code u)+7*pad u
def amount (a : α → Bool) (u : Tally.Program α) := base u+Tally.total a u
def wall (u : Tally.Program α) := 36+Tally.width (Tally.code u)+116*pad u
def west (u : Tally.Program α) := tape (blocks (pad u)) stock
def seed (a : α → Bool) (u : Tally.Program α) :=
  Rec.concat Finger.header 36 (tape (Weight.layout (Tally.script a (Tally.code u))) (west u))
def board (a : α → Bool) (u : Tally.Program α) := RingScan.row (steps (seed a u) 2)

theorem align (a : α → Bool) (u : Tally.Program α) :
    base u%12=0 ∧ amount a u%6=Tally.total a u%6 ∧
    parity (amount a u/6)=parity (Tally.total a u/6) := by
  unfold amount base pad parity
  refine ⟨by omega,by omega,?_⟩
  have e : (1+Tally.fee (Tally.code u)+7*(5*(1+Tally.fee (Tally.code u))%12)+Tally.total a u)/6%2=Tally.total a u/6%2 := by omega
  rw [e]

theorem guard (u : Tally.Program α) : 2≤wall u := by unfold wall;omega

theorem start (a : α → Bool) (u : Tally.Program α) :
    Future (seed a u) 36 (history.reverse++pattern 2) := by
  refine Race.Guard.agree (by decide) (Finger.start []) ?_
  intro i l
  rw [seed,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]

theorem raw (a : α → Bool) (u : Tally.Program α) :
    AtPlate (seed a u) (wall u) (amount a u) false := by
  have v := Tally.all a u 0
  rw [Nat.zero_add] at v
  obtain ⟨k,h,g⟩ := Weight.whole _ v.safe
  obtain ⟨w,c⟩ := Tally.fixed a (Tally.code u)
  rw [v.count,c,Nat.zero_add] at h
  rw [w,v.next,h] at g
  have d : drop (seed a u) 36=tape (Weight.layout (Tally.script a (Tally.code u))) (west u) :=
    Rec.tail _ _ _
  obtain ⟨s,l⟩ := Live.split (start a u)
  have t : Weight.State (seed a u) 36 1 2 := ⟨s,⟨l⟩⟩
  have e := Weight.cross g (by decide) t d
  obtain ⟨p,q⟩ := Weight.cross (chain (pad u)) (by omega) ⟨e.1,e.2⟩ (g.after d)
  rw [show amount a u=1+(Tally.fee (Tally.code u)+Tally.total a u)+7*pad u by unfold amount base;omega]
  exact ⟨⟨p,q⟩,(chain _).after (g.after d)⟩

end Input

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
