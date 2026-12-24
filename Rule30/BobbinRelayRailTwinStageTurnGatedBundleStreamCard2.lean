import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamPlan
import Rule30.BobbinRelayRailTwinFront2

/-!
Record 2 (hold) returns the full 22-trit rear marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

private def plate2_At1 : View := ⟨34,
    0x3dfcbff97,
    0x3cd4aaa95,
    0x4000400024000000440000000000000004004000200⟩

private theorem plate2_1 : link (image Short.mark) plate2_At1 (Twin.bits 2) 128=true := by
  decide +kernel

private def plate2_At2 : View := ⟨56,
    0xfff8e7f1cfe39f,
    0x5aa86550caa195,
    0x5440500004400000544000000000000054405000044⟩

private theorem plate2_2 : link plate2_At1 plate2_At2 ((Twin.bits 2) >>> 128) 128=true := by
  decide +kernel

private def plate2_At3 : View := ⟨74,
    0x2ffcfffdfffbfff7ffe,
    0x27acaf5d5ebabd757ae,
    0x4000000014000000400000000000000000000000140⟩

private theorem plate2_3 : link plate2_At2 plate2_At3 ((Twin.bits 2) >>> 256) 128=true := by
  decide +kernel

private def plate2_At4 : View := ⟨98,
    0x39f9fbf5faabf557eaafd55fa,
    0x296969556aaad555aaab5556a,
    0x400000010000000040000001000000004000000100⟩

private theorem plate2_4 : link plate2_At3 plate2_At4 ((Twin.bits 2) >>> 384) 128=true := by
  decide +kernel

private def plate2_At5 : View := ⟨119,
    0x7e39f9f7ffefffdfffbfff7ffefffd,
    0x2a1968b2d565aacb5596ab2d565aac,
    0x5450500054500000545000000000000054505000545⟩

private theorem plate2_5 : link plate2_At4 plate2_At5 ((Twin.bits 2) >>> 512) 128=true := by
  decide +kernel

private def plate2_At6 : View := ⟨134,
    0x3d77ffe9fdfffbfff7ffefffdfffbfff7f,
    0x2d52aaa8acb5596ab2d565aacb5596ab2d,
    0x10200000000000001000000000000000100000000⟩

private theorem plate2_6 : link plate2_At5 plate2_At6 ((Twin.bits 2) >>> 640) 128=true := by
  decide +kernel

private def plate2_At7 : View := ⟨151,
    0x7dceaaffff8f3f1e7e3cfc79f8f3f1e7e3cfc7,
    0x7cc6aab55e852d0a5a14b4296852d0a5a14b42,
    0x4020400024000000440000000000000004204000200⟩

private theorem plate2_7 : link plate2_At6 plate2_At7 ((Twin.bits 2) >>> 768) 128=true := by
  decide +kernel

private def plate2_At8 : View := ⟨164,
    0xef77fa7f7ffefffdfffbfff7ffefffdfffbfff7ff,
    0xa733aa2b2d565aacb5596ab2d565aacb5596ab2d5,
    0x4420600000200000442000000000000004206000002⟩

private theorem plate2_8 : link plate2_At7 plate2_At8 ((Twin.bits 2) >>> 896) 128=true := by
  decide +kernel

private def plate2_At9 : View := ⟨181,
    0x174aeeafa754eaa9d553aaa7554eaa9d553aaa7554eaa9,
    0x134a66aba5546aa8d551aaa35546aa8d551aaa35546aa8,
    0x200004000000040000000000000000002000040⟩

private theorem plate2_9 : link plate2_At8 plate2_At9 ((Twin.bits 2) >>> 1024) 128=true := by
  decide +kernel

private def plate2_At10 : View := ⟨202,
    0x3e8a9df9ffff7ffefffdfffbfff7ffefffdfffbfff7ffefffdf,
    0x2a8a8ce8aaab35566aacd559aab35566aacd559aab35566aacd,
    0x20200004200000000000000000000004002000000⟩

private theorem plate2_10 : link plate2_At9 plate2_At10 ((Twin.bits 2) >>> 1152) 128=true := by
  decide +kernel

private def plate2_At11 : View := ⟨220,
    0xe2aafddcfaaaaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d55,
    0x62aaacccbaaaaa35546aa8d551aaa35546aa8d551aaa35546aa8d55,
    0x410000000100000041000000000000004100000001⟩

private theorem plate2_11 : link plate2_At10 plate2_At11 ((Twin.bits 2) >>> 1280) 128=true := by
  decide +kernel

private def plate2_At12 : View := ⟨240,
    0xfcfe7f3fe2be3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cf,
    0xb4ba5d2d629a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a14b,
    0x3010200030100000301020003010000030102000301⟩

private theorem plate2_12 : link plate2_At11 plate2_At12 ((Twin.bits 2) >>> 1408) 128=true := by
  decide +kernel

private def plate2_At13 : View := ⟨262,
    0x3e7ffe55df7eef9f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1,
    0x1a5f5a54cb2ea696852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0,
    0x1000000010400000100000000000000000400000004⟩

private theorem plate2_13 : link plate2_At12 plate2_At13 ((Twin.bits 2) >>> 1536) 128=true := by
  decide +kernel

private def plate2_At14 : View := ⟨275,
    0x7f9f82ae77e9d53aaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d553aaa7554ea,
    0x569682aa52a9551aaa35546aa8d551aaa35546aa8d551aaa35546aa8d551aaa35546a,
    0x200000000000040000000000000004000000000⟩

private theorem plate2_14 : link plate2_At13 plate2_At14 ((Twin.bits 2) >>> 1664) 128=true := by
  decide +kernel

private def plate2_At15 : View := ⟨291,
    0x7f9ff579ffcfcfcfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e,
    0x2a955558ab4b4b4b4296852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a,
    0x400100000000000000000000000000004000000000⟩

private theorem plate2_15 : link plate2_At14 plate2_At15 ((Twin.bits 2) >>> 1792) 128=true := by
  decide +kernel

private def plate2_At16 : View := ⟨312,
    0x75ffffdce9eaa79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f,
    0x556aeacca8aaa296852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a14b429685,
    0x4040500010400000504000000000000000404000004⟩

private theorem plate2_16 : link plate2_At15 plate2_At16 ((Twin.bits 2) >>> 1920) 128=true := by
  decide +kernel

private def plate2_At17 : View := ⟨327,
    0x7fefeeffbcfff1cfbf9f7f3efe7dfcfbf9f7f3efe7dfcfbf9f7f3efe7dfcfbf9f7f3efe7dfcfbf9f7f,
    0x2aeae67594b550ca96952d2a5a54b4a96952d2a5a54b4a96952d2a5a54b4a96952d2a5a54b4a96952d,
    0x5400500014000000540000000000000054005000140⟩

private theorem plate2_17 : link plate2_At16 plate2_At17 ((Twin.bits 2) >>> 2048) 128=true := by
  decide +kernel

private def plate2_At18 : View := ⟨340,
    0x5feff157d7bfbdffffabff57feaffd5ffabff57feaffd5ffabff57feaffd5ffabff57feaffd5ffabff57f,
    0x5566b155d3abacaaeaa9d553aaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d553a,
    0x100010400000000000000000000000400000004⟩

private theorem plate2_18 : link plate2_At17 plate2_At18 ((Twin.bits 2) >>> 2176) 128=true := by
  decide +kernel

private def plate2_At19 : View := ⟨361,
    0x17ebbffaf7fc77550aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb8577,
    0x156a956ab55433550a6614cc29985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc2998533,
    0x5400500014000000540000000000000054005000140⟩

private theorem plate2_19 : link plate2_At18 plate2_At19 ((Twin.bits 2) >>> 2304) 128=true := by
  decide +kernel

private def plate2_At20 : View := ⟨376,
    0x8b9f94e9ddffffd5555faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55,
    0x8a969468cd6ad5555556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab555,
    0x100010000000040000000000000000000000000⟩

private theorem plate2_20 : link plate2_At19 plate2_At20 ((Twin.bits 2) >>> 2432) 128=true := by
  decide +kernel

private theorem plate2_21 : finalCheck plate2_At20 (train pulse endMark 21) ((Twin.bits 2) >>> 2560) 59=true := by
  decide +kernel

private theorem verified2 : Checked (image Short.mark) (train pulse endMark 21) (Twin.bits 2) 2619 :=
  (Bundle.glue plate2_1
    (Bundle.glue plate2_2
    (Bundle.glue plate2_3
    (Bundle.glue plate2_4
    (Bundle.glue plate2_5
    (Bundle.glue plate2_6
    (Bundle.glue plate2_7
    (Bundle.glue plate2_8
    (Bundle.glue plate2_9
    (Bundle.glue plate2_10
    (Bundle.glue plate2_11
    (Bundle.glue plate2_12
    (Bundle.glue plate2_13
    (Bundle.glue plate2_14
    (Bundle.glue plate2_15
    (Bundle.glue plate2_16
    (Bundle.glue plate2_17
    (Bundle.glue plate2_18
    (Bundle.glue plate2_19
    (Bundle.glue plate2_20
    (endBlock plate2_21)))))))))))))))))))))

theorem card2 : ReadyRecord 2 :=
  checkedRecord Twin.Front2.checked rfl rfl (by decide +kernel) verified2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
