import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeMode

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One 152-ray literal word amplifies the register decision into
a pulse count. Low adds one and high adds zero, while retaining
the register. A fresh unbounded series is possible on just this
single periodically repeated word.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

def gain := parse "0100100000"

private theorem a0 : Works (digits "200212200020") (digits "20020") [false] 1 := by
  apply single
  decide +kernel

private theorem a1 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply single
  decide +kernel

private theorem a2 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem a3 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply single
  decide +kernel

private theorem a4 : Works (digits "1220") (digits "1222") [true] 1 := by
  apply single
  decide +kernel

private theorem a5 : Works (digits "1222") (digits "20021220002") [false] 0 := by
  apply single
  decide +kernel

private theorem a6 : Works (digits "20021220002") (digits "20020201") [false] 1 := by
  apply single
  decide +kernel

private theorem a7 : Works (digits "20020201") (digits "202121") [false] 1 := by
  apply single
  decide +kernel

private theorem a8 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

private theorem a9 : Works (digits "20020201222") (digits "20212121") [false] 1 := by
  apply single
  decide +kernel

private theorem a10 : Works (digits "20212121") (digits "20021222120") [true] 1 := by
  apply single
  decide +kernel

private theorem a11 : Works (digits "20021222120") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

private theorem a12 : Works (digits "20020202") (digits "2021220") [false] 1 := by
  apply single
  decide +kernel

private theorem a13 : Works (digits "2021220") (digits "200212121") [true] 1 := by
  apply single
  decide +kernel

private theorem a14 : Works (digits "200212121") (digits "20020202") [false] 1 := by
  apply single
  decide +kernel

private theorem a15 : Works (digits "20020202") (digits "202122") [false] 1 := by
  apply single
  decide +kernel

private theorem a16 : Works (digits "202122") (digits "1222") [false] 1 := by
  apply single
  decide +kernel

private theorem a17 : Works (digits "1222") (digits "200212200020") [false] 0 := by
  apply single
  decide +kernel

private theorem a18 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply single
  decide +kernel

theorem gainWord (c : Bool) : Works (register c) (register c) gain (8+(!c).toNat) := by
  cases c
  · exact a9.follow (a10.follow (a11.follow (a12.follow (a13.follow (a14.follow (a15.follow (a16.follow (a17.follow (a18)))))))))
  · exact a0.follow (a1.follow (a2.follow (a3.follow (a4.follow (a5.follow (a6.follow (a7.follow (a3.follow (a8)))))))))

theorem advance {c : Bool} (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=prefixTape gain s) (a : Stable s) :
    Running (steps x 96) (n+152) (i+(!c).toNat) c ∧ drop (steps x 96) (n+152)=s := by
  have g : Running x (n+152) (8+(i+(!c).toNat)) c := by
    rw [show 8+(i+(!c).toNat)=i+(8+(!c).toNat) by omega]
    exact transfer (gainWord c) hn h d a
  exact ⟨g.delay,g.pulses.split.1.stock (endStock d) a⟩

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
