import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairDfa

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two fixed passive paths. One turns each head trace into a provisional marker. The other accepts a chosen register label and returns to the common zero-pair marker with a delay of 19 to 22 pulses.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Dfa
open Link

variable {x s : Tape} {n : Nat} {i : Fin 4} {p : Bits}

private theorem p69 : Works (digits "2220") (digits "200212201221") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem p70 : Works (digits "22001220002") (digits "20020201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p71 : Works (digits "220122020122") (digits "201220002") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p72 : Works (digits "201220002") (digits "2012202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p73 : Works (digits "2012202") (digits "202121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p74 : Works (digits "22012202001212201") (digits "20122012120201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p75 : Works (digits "20122012120201") (digits "2012201212201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p76 : Works (digits "2012201212201") (digits "201220122000") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p77 : Works (digits "201220122000") (digits "20122020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p78 : Works (digits "20122020202") (digits "20212121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p79 : Works (digits "12202122") (digits "200212200") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem p80 : Works (digits "200202000") (digits "200202000") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p81 : Works (digits "12202122") (digits "20021220002020202") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem p82 : Works (digits "20021220002020202") (digits "200212200020201222121") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p83 : Works (digits "200212200020201222121") (digits "2002020122212122201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p84 : Works (digits "2002020122212122201") (digits "20212121220121202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p85 : Works (digits "20212121220121202") (digits "2002122212012201221") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p86 : Works (digits "2002122212012201221") (digits "21201220") [true] 2 := by
  apply Field.single
  decide +kernel

private theorem p87 : Works (digits "21201220") (digits "2001220122") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p88 : Works (digits "2001220122") (digits "20012120") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p89 : Works (digits "20012120") (digits "20021221200") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p90 : Works (digits "20021221200") (digits "20020200") [false] 1 := by
  apply Field.single
  decide +kernel


def provisional : Fin 4 → Bits
  | 0 => (false,true)
  | 1 => (true,false)
  | 2 => (false,false)
  | _ => (true,true)

def slow : Fin 4 → Nat
  | 0 => 4
  | 1 => 5
  | 2 => 5
  | _ => 6

def outgoing : Fin 4 → Bits
  | 0 => (true,true)
  | 1 => (false,false)
  | 2 => (true,false)
  | _ => (false,true)

def frontWord := parse "000000"
def finish := parse "001000000001001110100000"

theorem collect (i : Fin 4) :
    Works (mark i) (label (provisional i)) frontWord (slow i) := by
  intro x s n
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact p69.follow (Link.e32.follow (Link.e31.follow
      (Link.e10.follow (Link.e35.follow Link.e2))))
  · exact p70.follow (Link.e14.follow (Link.e35.follow
      (Link.e2.follow (Link.e26.follow Link.e17))))
  · exact p71.follow (p72.follow (p73.follow
      (Link.e35.follow (Link.e2.follow Link.e26))))
  · exact p74.follow (p75.follow (p76.follow
      (p77.follow (p78.follow Link.e37))))

theorem put (i : Fin 4) :
    Works (label (outgoing i)) (register false) finish (19+i.val) := by
  intro x s n
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact p79.follow
      (Link.e23.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow
      (Link.e1.follow (Link.e24.follow (Link.e14.follow (Link.e35.follow
      (Link.e0.follow (Link.e23.follow (Link.e46.follow (Link.e10.follow
      (Link.e35.follow (Link.e42.follow (Link.e44.follow (Link.e44.follow
      (Link.e5.follow (Link.e55.follow (Link.e24.follow (Link.e14.follow
      (Link.e35.follow (Link.e2.follow Link.e26))))))))))))))))))))))
  · exact Link.e15.follow
      (Link.e35.follow (Link.e42.follow (Link.e5.follow (Link.e24.follow
      (Link.e14.follow (Link.e35.follow (Link.e1.follow (Link.e24.follow
      (Link.e14.follow (Link.e35.follow (Link.e42.follow (Link.e5.follow
      (Link.e24.follow (Link.e48.follow (p80.follow (Link.e47.follow
      (Link.e11.follow (Link.e62.follow (Link.e34.follow (Link.e19.follow
      (Link.e39.follow (Link.e6.follow Link.e26))))))))))))))))))))))
  · exact Link.e38.follow
      (Link.e1.follow (Link.e55.follow (Link.e24.follow (Link.e14.follow
      (Link.e35.follow (Link.e2.follow (Link.e26.follow (Link.e16.follow
      (Link.e37.follow (p81.follow (p82.follow (p83.follow
      (p84.follow (p85.follow (p86.follow (p87.follow
      (p88.follow (p89.follow (p90.follow (Link.e10.follow
      (Link.e35.follow (Link.e2.follow Link.e26))))))))))))))))))))))
  · exact Link.e26.follow
      (Link.e16.follow (Link.e62.follow (Link.e34.follow (Link.e19.follow
      (Link.e39.follow (Link.e6.follow (Link.e26.follow (Link.e16.follow
      (Link.e37.follow (p81.follow (p82.follow (p83.follow
      (p84.follow (p85.follow (p86.follow (p87.follow
      (p88.follow (p89.follow (p90.follow (Link.e10.follow
      (Link.e35.follow (Link.e2.follow Link.e26))))))))))))))))))))))

end Dfa

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
