import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWide
import Rule30.BobbinRelayRailTwinStageTurnGatedBundlePlate
import Rule30.BobbinRelayRailTwinStageRaceGuardStable

/-!
The full arithmetic plate followed by a 195-ray zero detector.
The detector reads the modified count and writes a selected marker.
Each of the four cases still has the original rear count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

def intact : Bool → Trace
  | false => digits "02021212121022102221022102210020202022102210222102122120202121022221202000221020222120202020020200202210212100221212222212002121022102221"
  | true => digits "02022212002122120022102221212022120022121222102210221210020200202210212020"

private def moreLowAt1 : View := ⟨195,
    0x3f4fe9553f4ef9f5ffd77dffa9eebbff77fa7a77cbfe7e3cf,
    0x2d456955154a69755ad52caba8a6a955356a2a334ad65a14b,
    0x10100000100000105000000000000000500000001⟩

private theorem moreLow1 : link (image wide) moreLowAt1 (plate false) 128=true := by
  decide +kernel

private def moreLowAt2 : View := ⟨216,
    0xffffc1f7fbfefff773f7fbfbfeaef7ffcfdfd4bf8abf777eeefddd,
    0x5ad541755956b55331757aa956a6757ac5d5d4aa8aab335666accd,
    0x5050500000000000505000000000000050505000000⟩

private theorem moreLow2 : link moreLowAt1 moreLowAt2 ((plate false) >>> 128) 128=true := by
  decide +kernel

private def moreLowAt3 : View := ⟨235,
    0x7efffd3bd5dff55f8f7770febbbbfff1fbff9fefffdfe87d50faa1f543e,
    0x2ead5d2954cab5558b333056a9996ab179aa95a755d5a85d50baa17542e,
    0x1050000010500000105000000000000010500000105⟩

private theorem moreLow3 : link moreLowAt2 moreLowAt3 ((plate false) >>> 256) 128=true := by
  decide +kernel

private def moreLowAt4 : View := ⟨245,
    0x1fbf7e55ddd3dff57ef9dfdf8fcaabfe05557eff745574aae955d2aba5574a,
    0x15952a54cd514ab55e694ad68b4aaaaa05555e6b545534aa6954d2a9a5534a,
    0x2000400000000000200000000000000000004000000⟩

private theorem moreLow4 : link moreLowAt3 moreLowAt4 ((plate false) >>> 384) 128=true := by
  decide +kernel

private def moreLowAt5 : View := ⟨266,
    0x1dcf5fc7a7a7f952af5fdfaf7777fee7e53ffe3bffffdeefbddf7bbef77deefbddf,
    0xccb5542a2a5a952ab574aa73333ae65a515561aaaab4e669ccd399a7334e669ccd,
    0x5000400010000000500000000000000000004000100⟩

private theorem moreLow5 : link moreLowAt4 moreLowAt5 ((plate false) >>> 512) 128=true := by
  decide +kernel

private def moreLowAt6 : View := ⟨285,
    0x1dd3d3f3a7bbefff7ffbbbfea81df9fff7fabbff9cfef9fdf3fbe7f7cfef9fdf3fbe7f7c,
    0x14d15152a29aebaf5aa99956a80ca95575aaa95694be697cd2f9a5f34be697cd2f9a5f34,
    0x5400400014000000540040001400000054004000140⟩

private theorem moreLow6 : link moreLowAt5 moreLowAt6 ((plate false) >>> 640) 128=true := by
  decide +kernel

private def moreLowAt7 : View := ⟨302,
    0x1e87d774ffe55fdf2afdfdfebbbbbfffcffdcebf557eaafd55faabf557eaafd55faabf557eaa,
    0xa85d35455a555cd2abd5d5a9999ab554b5ccaad555aaab5556aaad555aaab5556aaad555aaa,
    0x400100010000000040000000000000004000000000⟩

private theorem moreLow7 : link moreLowAt6 moreLowAt7 ((plate false) >>> 768) 128=true := by
  decide +kernel

private def moreLowAt8 : View := ⟨322,
    0x3fffdeff7dd2aaaaa15defffc7d7fd5ff9efc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ff,
    0x2aab4eab2cd2aaaaa14d655545d55555e96545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d5,
    0x2000200000000000240000000000000004002000000⟩

private theorem moreLow8 : link moreLowAt7 moreLowAt8 ((plate false) >>> 896) 128=true := by
  decide +kernel

private theorem moreLow9 : finalCheck moreLowAt8 (train pulse (intact false) (reserve false)) ((plate false) >>> 1024) 96=true := by
  decide +kernel

private theorem lowCheck : Checked (image wide) (train pulse (intact false) (reserve false)) (plate false) 1120 :=
  (Bundle.glue moreLow1
    (Bundle.glue moreLow2
    (Bundle.glue moreLow3
    (Bundle.glue moreLow4
    (Bundle.glue moreLow5
    (Bundle.glue moreLow6
    (Bundle.glue moreLow7
    (Bundle.glue moreLow8
    (endBlock moreLow9)))))))))

private def moreHighAt1 : View := ⟨195,
    0x3f4fe9553f4ef9f5ffd77dffa9eebbff77fa7a77cbfe7e3cf,
    0x2d456955154a69755ad52caba8a6a955356a2a334ad65a14b,
    0x10100000100000105000000000000000500000001⟩

private theorem moreHigh1 : link (image wide) moreHighAt1 (plate true) 128=true := by
  decide +kernel

private def moreHighAt2 : View := ⟨210,
    0x2fef7ff9f7fbff9f95fffee9573fff2bff7eeeeeeafd77eeefddd,
    0x2aeb2aa97579569694eaaa69532d5529d75e66666aad35666accd,
    0x500014000000000000000000000000005000140⟩

private theorem moreHigh2 : link moreHighAt1 moreHighAt2 ((plate true) >>> 128) 128=true := by
  decide +kernel

private def moreHighAt3 : View := ⟨231,
    0x5fffe74f3f7ceff2a15ffc7e55fcff0faeee77feffea87d50faa1f543e,
    0x4d55a5452d34a552a14d545a54d4ab0ba666355e6aea85d50baa17542e,
    0x6000600024000000600000000000000000006000240⟩

private theorem moreHigh3 : link moreHighAt2 moreHighAt3 ((plate true) >>> 256) 128=true := by
  decide +kernel

private def moreHighAt4 : View := ⟨252,
    0x7e55d77ff7fd7f3a7e9dd5470ffeaa9ee97f9faaaba5574aae955d2aba5574a,
    0x5a54d52af2ad552a2a94d5430b5aaa8a695696aaa9a5534aa6954d2a9a5534a,
    0x5000500010000000500000000000000000004000100⟩

private theorem moreHigh4 : link moreHighAt3 moreHighAt4 ((plate true) >>> 384) 128=true := by
  decide +kernel

private def moreHighAt5 : View := ⟨271,
    0x77e9c577ab9f9d72fffe9e9fddf7ffa75fbddf7bbef77deefbddf7bbef77deefbddf,
    0x52a8c532aa969552aaaa8a95d4d2d6a5569ccd399a7334e669ccd399a7334e669ccd,
    0x5400600014000000540060001400000054006000140⟩

private theorem moreHigh5 : link moreHighAt4 moreHighAt5 ((plate true) >>> 512) 128=true := by
  decide +kernel

private def moreHighAt6 : View := ⟨289,
    0x1bfebfe2b8abff2a7df7afcfcfc53f39fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7c,
    0x196a9d6298aab52a2cb2ab4b4ac52d297cd2f9a5f34be697cd2f9a5f34be697cd2f9a5f34,
    0x20400000000000040000000000000000204000000⟩

private theorem moreHigh6 : link moreHighAt5 moreHighAt6 ((plate true) >>> 640) 128=true := by
  decide +kernel

private def moreHighAt7 : View := ⟨306,
    0x3bf7fff7777dce7aeffaabffbefd7eaafd55faabf557eaafd55faabf557eaafd55faabf557eaa,
    0x197556b3332cc65aa55aaab59a555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaa,
    0x1040100000000000104000000000000000401000000⟩

private theorem moreHigh7 : link moreHighAt6 moreHighAt7 ((plate true) >>> 768) 128=true := by
  decide +kernel

private def moreHighAt8 : View := ⟨324,
    0xebf9f9ffbbffbddcfcf5dc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ff,
    0x6aa9696b99d69cccb4b4cc5aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d5,
    0x1410100000100000141000000000000004101000001⟩

private theorem moreHigh8 : link moreHighAt7 moreHighAt8 ((plate true) >>> 896) 128=true := by
  decide +kernel

private theorem moreHigh9 : finalCheck moreHighAt8 (train pulse (intact true) (reserve true)) ((plate true) >>> 1024) 96=true := by
  decide +kernel

private theorem highCheck : Checked (image wide) (train pulse (intact true) (reserve true)) (plate true) 1120 :=
  (Bundle.glue moreHigh1
    (Bundle.glue moreHigh2
    (Bundle.glue moreHigh3
    (Bundle.glue moreHigh4
    (Bundle.glue moreHigh5
    (Bundle.glue moreHigh6
    (Bundle.glue moreHigh7
    (Bundle.glue moreHigh8
    (endBlock moreHigh9)))))))))

variable {x : Tape} {n j : Nat} {b c : Bool}

theorem intactAcross (h : At x n (train pulse wide j)) (w : Window x n 1120 (plate b).testBit) :
    At x (n+1120) (train pulse (intact b) (j+reserve b)) := by
  apply certifiedTrain (steadyBits b) _ h w
  cases b
  · exact lowCheck
  exact highCheck

def residual : Bool → Bool → Trace
  | false,false => digits "02021212121212100202121212121210221202210202000212121200202210221022102022102212022212000020212212102210222102120"
  | false,true => digits "0202121212121221022212120222121202022212121021221202021200221000221210022121202002020002210221200221212222212020202020"
  | true,false => digits "020222120021221200212212002120020212212120221020212121212002"
  | true,true => digits "020212121212122120021221212121202022212120221000212121212"

private theorem valid (b c : Bool) : Checked (image (intact b)) (train pulse (residual b c) 3)
    (Race.Guard.bits c) 195 := by
  constructor
  cases b <;> cases c <;> decide +kernel

theorem protect (h : At x n (train pulse (intact b) j))
    (w : Window x n 195 (Race.Guard.bits c).testBit) :
    At x (n+195) (train pulse (residual b c) (j+3)) :=
  certifiedTrain (Race.Guard.Stable.guard c) (valid b c) h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
