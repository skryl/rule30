import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFive

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The first permutation is the transposition of states one and two. It preserves the fifth state with its extra pulse, at the same fixed cut as the four ordinary markers.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

def swap : Map
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3
  | _ => 4

namespace Swap

def word : Nat := 0x14c
def lead := (digits "12121").reverse
def bridge := parse "00000"

def mark : Digit → Trace
  | 0 => digits "220202"
  | 1 => digits "22012201222"
  | 2 => digits "220122201220"
  | 3 => digits "2200020"
  | _ => digits "220122012202021220"

theorem test : ∀j : Digit, examine 8 word [] (front j) (lead.reverse++mark j)=true ∧
    4≤(front j).length := by decide +kernel

private theorem p69 : Works (digits "220202") (digits "1220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p70 : Works (digits "22012201222") (digits "2012202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p71 : Works (digits "2012202") (digits "202121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p72 : Works (digits "220122201220") (digits "2012201220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p73 : Works (digits "2012201220") (digits "2012202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p74 : Works (digits "2200020") (digits "202122") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p75 : Works (digits "220122012202021220") (digits "2012201222121220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p76 : Works (digits "2012201222121220") (digits "201220121222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p77 : Works (digits "201220121222") (digits "20122012201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p78 : Works (digits "20122012201") (digits "20122020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p79 : Works (digits "20122020202") (digits "202121212") [false] 1 := by
  apply Field.single
  decide +kernel

theorem collect (j : Digit) :
    Works (mark j) (label (pair (swap j))) bridge (4+count (swap j)) := by
  intro x s n
  have h := (show ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) j
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact p69.follow (Link.e2.follow
      (Link.e26.follow (Link.e16.follow Link.e37)))
  · exact p70.follow (p71.follow
      (Link.e35.follow (Link.e2.follow Link.e26)))
  · exact p72.follow (p73.follow
      (p71.follow (Link.e35.follow Link.e2)))
  · exact p74.follow (Link.e39.follow
      (Link.e6.follow (Link.e26.follow Link.e17)))
  · exact p75.follow (p76.follow
      (p77.follow (p78.follow p79)))

def load (s : Tape) := Rec.concat word.testBit 10
  (Repeat.unscan lead (prefixTape bridge (reserve 4 s)))

theorem run (hn : 2≤n) (h : State x n j) (d : drop x n=load s) :
    State (steps x 53) (n+80) (swap j) ∧ drop (steps x 53) (n+80)=s := by
  obtain ⟨w,z⟩ := Stage.unpack d
  obtain ⟨v,r⟩ := test j
  rw [past_irrelevant r _ _ _ (trace x n 4)] at v
  obtain ⟨m,t⟩ := Live.split (examine_ok (l:=8) hn w rfl (arrive h) v)
  have e : drop (steps x 5) (n+10)=prefixTape bridge (reserve 4 s) := by
    rw [Repeat.before,show trace (steps x 5) (n+10) 5=lead from m,z,Repeat.packed]
  rw [show 53=5+48 from rfl,steps_add]
  exact settle (collect j) (by omega) ⟨t⟩ e

end Swap

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
