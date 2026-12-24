import Rule30.BobbinRelayRailTwinStageTurnGatedBundlePrime

/-!
One speed record follows the rear-to-front transfer. The entire rear
count is identified by the terminal trit after a branch-specific offset.
The branch can be distinguished by a common sample first.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 180000000

def plate (b : Bool) := Double.stem ||| (Double.suffix b <<< 130) ||| (Race.plusBits <<< 407)
def reserve (b : Bool) := if b then 17 else 13
def terminal (b : Bool) := if b then pulse.take 4 ++ digits "221200212" else
  pulse.take 13 ++ digits "210222102"

theorem steadyBits (b : Bool) : Steady pulse pulse (plate b) 1120 := by
  cases b <;> apply steady <;> decide +kernel

private def emptyAt1 : View := ⟨143,
    0x1f5ffd77dffa9eebbff77fa7a77cbfe7e3cf,
    0x1755ad52caba8a6a955356a2a334ad65a14b,
    0x410000010100000141000000000000004100000001⟩

private theorem empty1 : link (image long) emptyAt1 (plate false) 128=true := by
  decide +kernel

private def emptyAt2 : View := ⟨159,
    0x7773f7fbfbfeaef7ffcfdfd4bf8abf777eeefddd,
    0x5331757aa956a6757ac5d5d4aa8aab335666accd,
    0x10200010200000001020001020000000102000102⟩

private theorem empty2 : link emptyAt1 emptyAt2 ((plate false) >>> 128) 128=true := by
  decide +kernel

private def emptyAt3 : View := ⟨177,
    0x1f8f7770febbbbfff1fbff9fefffdfe87d50faa1f543e,
    0x158b333056a9996ab179aa95a755d5a85d50baa17542e,
    0x5400400010000000540040001000000054004000100⟩

private theorem empty3 : link emptyAt2 emptyAt3 ((plate false) >>> 256) 128=true := by
  decide +kernel

private def emptyAt4 : View := ⟨195,
    0x7f57ef9dfdf8fcaabfe05557eff745574aae955d2aba5574a,
    0x2b55e694ad68b4aaaaa05555e6b545534aa6954d2a9a5534a,
    0x1410100004100000141000000000000014101000041⟩

private theorem empty4 : link emptyAt3 emptyAt4 ((plate false) >>> 384) 128=true := by
  decide +kernel

private def emptyAt5 : View := ⟨215,
    0x152af5fdfaf7777fee7e53ffe3bffffdeefbddf7bbef77deefbddf,
    0x152ab574aa73333ae65a515561aaaab4e669ccd399a7334e669ccd,
    0x400000010000000140000000000000000000000000⟩

private theorem empty5 : link emptyAt4 emptyAt5 ((plate false) >>> 512) 128=true := by
  decide +kernel

private def emptyAt6 : View := ⟨232,
    0xff7ffbbbfea81df9fff7fabbff9cfef9fdf3fbe7f7cfef9fdf3fbe7f7c,
    0xaf5aa99956a80ca95575aaa95694be697cd2f9a5f34be697cd2f9a5f34,
    0x5000400010000000500040001000000050004000100⟩

private theorem empty6 : link emptyAt5 emptyAt6 ((plate false) >>> 640) 128=true := by
  decide +kernel

private def emptyAt7 : View := ⟨247,
    0x5f2afdfdfebbbbbfffcffdcebf557eaafd55faabf557eaafd55faabf557eaa,
    0x4d2abd5d5a9999ab554b5ccaad555aaab5556aaad555aaab5556aaad555aaa,
    0x4000400010000000400000000000000000000000100⟩

private theorem empty7 : link emptyAt6 emptyAt7 ((plate false) >>> 768) 128=true := by
  decide +kernel

private def emptyAt8 : View := ⟨260,
    0xa15defffc7d7fd5ff9efc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ff,
    0xa14d655545d55555e96545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d5,
    0x10000000200000000000000000002000000⟩

private theorem empty8 : link emptyAt7 emptyAt8 ((plate false) >>> 896) 128=true := by
  decide +kernel

private theorem empty9 : finalCheck emptyAt8 (train pulse (terminal false) (reserve false)) ((plate false) >>> 1024) 96=true := by
  decide +kernel

private theorem testLow : Checked (image long) (train pulse (terminal false) (reserve false)) (plate false) 1120 :=
  (Bundle.glue empty1
    (Bundle.glue empty2
    (Bundle.glue empty3
    (Bundle.glue empty4
    (Bundle.glue empty5
    (Bundle.glue empty6
    (Bundle.glue empty7
    (Bundle.glue empty8
    (endBlock empty9)))))))))

private def liveAt1 : View := ⟨143,
    0x1f5ffd77dffa9eebbff77fa7a77cbfe7e3cf,
    0x1755ad52caba8a6a955356a2a334ad65a14b,
    0x410000010100000141000000000000004100000001⟩

private theorem live1 : link (image long) liveAt1 (plate true) 128=true := by
  decide +kernel

private def liveAt2 : View := ⟨163,
    0x7f9f95fffee9573fff2bff7eeeeeeafd77eeefddd,
    0x569694eaaa69532d5529d75e66666aad35666accd,
    0x3010200000000000301020000000000030102000000⟩

private theorem live2 : link liveAt1 liveAt2 ((plate true) >>> 128) 128=true := by
  decide +kernel

private def liveAt3 : View := ⟨180,
    0xff2a15ffc7e55fcff0faeee77feffea87d50faa1f543e,
    0x552a14d545a54d4ab0ba666355e6aea85d50baa17542e,
    0x1040100010400000104000000000000010401000104⟩

private theorem live3 : link liveAt2 liveAt3 ((plate true) >>> 256) 128=true := by
  decide +kernel

private def liveAt4 : View := ⟨195,
    0x3a7e9dd5470ffeaa9ee97f9faaaba5574aae955d2aba5574a,
    0x2a2a94d5430b5aaa8a695696aaa9a5534aa6954d2a9a5534a,
    0x4000500000000000500000000000000000004000000⟩

private theorem live4 : link liveAt3 liveAt4 ((plate true) >>> 384) 128=true := by
  decide +kernel

private def liveAt5 : View := ⟨210,
    0x2fffe9e9fddf7ffa75fbddf7bbef77deefbddf7bbef77deefbddf,
    0x2aaaa8a95d4d2d6a5569ccd399a7334e669ccd399a7334e669ccd,
    0x5010500010100000501000000000000050105000101⟩

private theorem live5 : link liveAt4 liveAt5 ((plate true) >>> 512) 128=true := by
  decide +kernel

private def liveAt6 : View := ⟨226,
    0x3df7afcfcfc53f39fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7c,
    0x2cb2ab4b4ac52d297cd2f9a5f34be697cd2f9a5f34be697cd2f9a5f34,
    0x3030300030300000303030003030000030303000303⟩

private theorem live6 : link liveAt5 liveAt6 ((plate true) >>> 640) 128=true := by
  decide +kernel

private def liveAt7 : View := ⟨242,
    0x2ffaabffbefd7eaafd55faabf557eaafd55faabf557eaafd55faabf557eaa,
    0x255aaab59a555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaa,
    0x24000000040000000000000000000000240⟩

private theorem live7 : link liveAt6 liveAt7 ((plate true) >>> 768) 128=true := by
  decide +kernel

private def liveAt8 : View := ⟨255,
    0x4f5dc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ff,
    0x4b4cc5aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d5,
    0x2000200004000000240000000000000004002000040⟩

private theorem live8 : link liveAt7 liveAt8 ((plate true) >>> 896) 128=true := by
  decide +kernel

private theorem live9 : finalCheck liveAt8 (train pulse (terminal true) (reserve true)) ((plate true) >>> 1024) 96=true := by
  decide +kernel

private theorem testHigh : Checked (image long) (train pulse (terminal true) (reserve true)) (plate true) 1120 :=
  (Bundle.glue live1
    (Bundle.glue live2
    (Bundle.glue live3
    (Bundle.glue live4
    (Bundle.glue live5
    (Bundle.glue live6
    (Bundle.glue live7
    (Bundle.glue live8
    (endBlock live9)))))))))

private theorem plateTest (b : Bool) :
    Checked (image long) (train pulse (terminal b) (reserve b)) (plate b) 1120 := by
  cases b
  · exact testLow
  exact testHigh

variable {b : Bool} {x : Tape} {n j : Nat}

theorem joinPlate (u : Window x n 130 Double.stem.testBit)
    (v : Window x (n+130) 277 (Double.suffix b).testBit)
    (w : Window x (n+407) 713 Race.plus) :
    Window x n 1120 (plate b).testBit := by
  intro k hk
  by_cases l : k<130
  · have e : plate b%2^130=Double.stem := by cases b <;> decide +kernel
    have f := congrArg (fun x : Nat => x.testBit k) e
    rw [u _ l]
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] using f.symm
  by_cases t : k<407
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 130≤k by omega)
    have e : (plate b >>> 130)%2^277=Double.suffix b := by cases b <;> decide +kernel
    have f := congrArg (fun x : Nat => x.testBit r) e
    rw [←Nat.add_assoc,v _ (by omega)]
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true (show r<277 by omega),
      Bool.true_and,Nat.testBit_shiftRight] using f.symm
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 407≤k by omega)
  have e : plate b >>> 407=Race.plusBits := by cases b <;> decide +kernel
  rw [←Nat.add_assoc,w _ (by omega),Race.plus,←e,Nat.testBit_shiftRight]

theorem carries (h : At x n (train pulse long j))
    (w : Window x n 1120 (plate b).testBit) :
    At x (n+1120) (train pulse (terminal b) (j+reserve b)) :=
  certifiedTrain (steadyBits b) (plateTest b) h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
