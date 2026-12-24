import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamPlan
import Rule30.BobbinRelayRailTwinFront4

/-!
Record 4 (rear increment) returns the full 22-trit rear marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

private def plate4_At1 : View := ⟨34,
    0x3dfcbff97,
    0x3cd4aaa95,
    0x4000400024000000440000000000000004004000200⟩

private theorem plate4_1 : link (image Short.mark) plate4_At1 (Twin.bits 4) 128=true := by
  decide +kernel

private def plate4_At2 : View := ⟨56,
    0xfff8e7f1cfe39f,
    0x5aa86550caa195,
    0x5440500004400000544000000000000054405000044⟩

private theorem plate4_2 : link plate4_At1 plate4_At2 ((Twin.bits 4) >>> 128) 128=true := by
  decide +kernel

private def plate4_At3 : View := ⟨74,
    0x2ffcfffdfffbfff7ffe,
    0x27acaf5d5ebabd757ae,
    0x4000000014000000400000000000000000000000140⟩

private theorem plate4_3 : link plate4_At2 plate4_At3 ((Twin.bits 4) >>> 256) 128=true := by
  decide +kernel

private def plate4_At4 : View := ⟨98,
    0x39f9fbf5faabf557eaafd55fa,
    0x296969556aaad555aaab5556a,
    0x400000010000000040000001000000004000000100⟩

private theorem plate4_4 : link plate4_At3 plate4_At4 ((Twin.bits 4) >>> 384) 128=true := by
  decide +kernel

private def plate4_At5 : View := ⟨119,
    0x7e39f9f7ffefffdfffbfff7ffefffd,
    0x2a1968b2d565aacb5596ab2d565aac,
    0x5450500054500000545000000000000054505000545⟩

private theorem plate4_5 : link plate4_At4 plate4_At5 ((Twin.bits 4) >>> 512) 128=true := by
  decide +kernel

private def plate4_At6 : View := ⟨134,
    0x3d77ffe9fdfffbfff7ffefffdfffbfff7f,
    0x2d52aaa8acb5596ab2d565aacb5596ab2d,
    0x10200000000000001000000000000000100000000⟩

private theorem plate4_6 : link plate4_At5 plate4_At6 ((Twin.bits 4) >>> 640) 128=true := by
  decide +kernel

private def plate4_At7 : View := ⟨151,
    0x7dceaaffff8f3f1e7e3cfc79f8f3f1e7e3cfc7,
    0x7cc6aab55e852d0a5a14b4296852d0a5a14b42,
    0x4020400024000000440000000000000004204000200⟩

private theorem plate4_7 : link plate4_At6 plate4_At7 ((Twin.bits 4) >>> 768) 128=true := by
  decide +kernel

private def plate4_At8 : View := ⟨164,
    0xef77fa7f7ffefffdfffbfff7ffefffdfffbfff7ff,
    0xa733aa2b2d565aacb5596ab2d565aacb5596ab2d5,
    0x4420600000200000442000000000000004206000002⟩

private theorem plate4_8 : link plate4_At7 plate4_At8 ((Twin.bits 4) >>> 896) 128=true := by
  decide +kernel

private def plate4_At9 : View := ⟨181,
    0x174aeeafa754eaa9d553aaa7554eaa9d553aaa7554eaa9,
    0x134a66aba5546aa8d551aaa35546aa8d551aaa35546aa8,
    0x200004000000040000000000000000002000040⟩

private theorem plate4_9 : link plate4_At8 plate4_At9 ((Twin.bits 4) >>> 1024) 128=true := by
  decide +kernel

private def plate4_At10 : View := ⟨202,
    0x3e8a9df9ffff7ffefffdfffbfff7ffefffdfffbfff7ffefffdf,
    0x2a8a8ce8aaab35566aacd559aab35566aacd559aab35566aacd,
    0x20200004200000000000000000000004002000000⟩

private theorem plate4_10 : link plate4_At9 plate4_At10 ((Twin.bits 4) >>> 1152) 128=true := by
  decide +kernel

private def plate4_At11 : View := ⟨220,
    0xe2aafddcfaaaaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d55,
    0x62aaacccbaaaaa35546aa8d551aaa35546aa8d551aaa35546aa8d55,
    0x410000000100000041000000000000004100000001⟩

private theorem plate4_11 : link plate4_At10 plate4_At11 ((Twin.bits 4) >>> 1280) 128=true := by
  decide +kernel

private def plate4_At12 : View := ⟨240,
    0xfcfe7f3fe2be3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cf,
    0xb4ba5d2d629a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a14b,
    0x3010200030100000301020003010000030102000301⟩

private theorem plate4_12 : link plate4_At11 plate4_At12 ((Twin.bits 4) >>> 1408) 128=true := by
  decide +kernel

private def plate4_At13 : View := ⟨262,
    0x3e7ffe55df7eef9f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1,
    0x1a5f5a54cb2ea696852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0,
    0x1000000010400000100000000000000000400000004⟩

private theorem plate4_13 : link plate4_At12 plate4_At13 ((Twin.bits 4) >>> 1536) 128=true := by
  decide +kernel

private def plate4_At14 : View := ⟨275,
    0x7f9f82ae77e9d53aaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d553aaa7554ea,
    0x569682aa52a9551aaa35546aa8d551aaa35546aa8d551aaa35546aa8d551aaa35546a,
    0x200000000000040000000000000004000000000⟩

private theorem plate4_14 : link plate4_At13 plate4_At14 ((Twin.bits 4) >>> 1664) 128=true := by
  decide +kernel

private def plate4_At15 : View := ⟨291,
    0x7f9ff579ffcfcfcfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e,
    0x2a955558ab4b4b4b4296852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a,
    0x400100000000000000000000000000004000000000⟩

private theorem plate4_15 : link plate4_At14 plate4_At15 ((Twin.bits 4) >>> 1792) 128=true := by
  decide +kernel

private def plate4_At16 : View := ⟨312,
    0x75ffffdce9eaa79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f,
    0x556aeacca8aaa296852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a14b429685,
    0x4040500010400000504000000000000000404000004⟩

private theorem plate4_16 : link plate4_At15 plate4_At16 ((Twin.bits 4) >>> 1920) 128=true := by
  decide +kernel

private def plate4_At17 : View := ⟨325,
    0x1ffe1fcfff7fd39f5dfebbfd77faeff5dfebbfd77faeff5dfebbfd77faeff5dfebbfd77faeff5dfebb,
    0x15560acb5755529754aea95d52baa5754aea95d52baa5754aea95d52baa5754aea95d52baa5754aea9,
    0x3000300030000000300030003000000030003000300⟩

private theorem plate4_17 : link plate4_At16 plate4_At17 ((Twin.bits 4) >>> 2048) 128=true := by
  decide +kernel

private def plate4_At18 : View := ⟨346,
    0x3fffeeff2a5555de9ebd3d7a7af4f5e9ebd3d7a7af4f5e9ebd3d7a7af4f5e9ebd3d7a7af4f5e9ebd3d7a7af,
    0x2aaae6752a5554ce8a9d153a2a7454e8a9d153a2a7454e8a9d153a2a7454e8a9d153a2a7454e8a9d153a2a7,
    0x6420600024200000642000000000000004206000242⟩

private theorem plate4_18 : link plate4_At17 plate4_At18 ((Twin.bits 4) >>> 2176) 128=true := by
  decide +kernel

private def plate4_At19 : View := ⟨362,
    0x3fe0a7ffffaa85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb8577,
    0x2d60a5ab56aa85330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc2998533,
    0x10000030000000001000000000000000100000300⟩

private theorem plate4_19 : link plate4_At18 plate4_At19 ((Twin.bits 4) >>> 2304) 128=true := by
  decide +kernel

private def plate4_At20 : View := ⟨378,
    0xaffd7f9fffeaaaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55,
    0xa6ad56956aaaaaab5556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab555,
    0x10000000040000000000000000000000000⟩

private theorem plate4_20 : link plate4_At19 plate4_At20 ((Twin.bits 4) >>> 2432) 128=true := by
  decide +kernel

private theorem plate4_21 : finalCheck plate4_At20 (train pulse endMark 22) ((Twin.bits 4) >>> 2560) 59=true := by
  decide +kernel

private theorem verified4 : Checked (image Short.mark) (train pulse endMark 22) (Twin.bits 4) 2619 :=
  (Bundle.glue plate4_1
    (Bundle.glue plate4_2
    (Bundle.glue plate4_3
    (Bundle.glue plate4_4
    (Bundle.glue plate4_5
    (Bundle.glue plate4_6
    (Bundle.glue plate4_7
    (Bundle.glue plate4_8
    (Bundle.glue plate4_9
    (Bundle.glue plate4_10
    (Bundle.glue plate4_11
    (Bundle.glue plate4_12
    (Bundle.glue plate4_13
    (Bundle.glue plate4_14
    (Bundle.glue plate4_15
    (Bundle.glue plate4_16
    (Bundle.glue plate4_17
    (Bundle.glue plate4_18
    (Bundle.glue plate4_19
    (Bundle.glue plate4_20
    (endBlock plate4_21)))))))))))))))))))))

theorem card4 : ReadyRecord 4 :=
  checkedRecord Twin.Front4.checked rfl rfl (by decide +kernel) verified4

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
