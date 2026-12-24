import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamPlan
import Rule30.BobbinRelayRailTwinFront3

/-!
Record 3 (rear decrement) returns the full 22-trit rear marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

private def plate3_At1 : View := ⟨28,
    0x1e9e953,
    0xa8a951,
    0x400000010000000040000000000000000000000000⟩

private theorem plate3_1 : link (image Short.mark) plate3_At1 (Twin.bits 3) 128=true := by
  decide +kernel

private def plate3_At2 : View := ⟨49,
    0x1ffffd77faeff,
    0x1aaaad52aaa55,
    0x200004000000000000000000000000002000000⟩

private theorem plate3_2 : link plate3_At1 plate3_At2 ((Twin.bits 3) >>> 128) 128=true := by
  decide +kernel

private def plate3_At3 : View := ⟨66,
    0x2aabeefbddf7bbef7,
    0x2aa9e669ccd399a73,
    0x300010000000000000000000000000002000100⟩

private theorem plate3_3 : link plate3_At2 plate3_At3 ((Twin.bits 3) >>> 256) 128=true := by
  decide +kernel

private def plate3_At4 : View := ⟨86,
    0x3ffefdf153d2a7a54f4a9e,
    0x2b5654b15152a2a5454a8a,
    0x3030300030300000303030003030000030303000303⟩

private theorem plate3_4 : link plate3_At3 plate3_At4 ((Twin.bits 3) >>> 384) 128=true := by
  decide +kernel

private def plate3_At5 : View := ⟨105,
    0x15fdffffabff57feaffd5ffabff,
    0x155d6aeaa9d553aaa7554eaa9d5,
    0x200010000000200000000000000000002000100⟩

private theorem plate3_5 : link plate3_At4 plate3_At5 ((Twin.bits 3) >>> 512) 128=true := by
  decide +kernel

private def plate3_At6 : View := ⟨124,
    0xaffd5ff9fffbfff7ffefffdfffbfff7,
    0xaad54f595ebabd757aeaf5d5ebabd75,
    0x3000300030000000300000000000000000002000300⟩

private theorem plate3_6 : link plate3_At5 plate3_At6 ((Twin.bits 3) >>> 640) 128=true := by
  decide +kernel

private def plate3_At7 : View := ⟨145,
    0x1d5dfff74affffefffdfffbfff7ffefffdfff,
    0x1554b5534aaad5e5abcb5796af2d5e5abcb57,
    0x2030200010200000203020001020000020302000102⟩

private theorem plate3_7 : link plate3_At6 plate3_At7 ((Twin.bits 3) >>> 768) 128=true := by
  decide +kernel

private def plate3_At8 : View := ⟨169,
    0x1775fdfddfa7ffefffdfffbfff7ffefffdfffbfff7f,
    0x13355cf4d5a57aeaf5d5ebabd757aeaf5d5ebabd757,
    0x2000200004000000240000000000000004002000000⟩

private theorem plate3_8 : link plate3_At7 plate3_At8 ((Twin.bits 3) >>> 896) 128=true := by
  decide +kernel

private def plate3_At9 : View := ⟨188,
    0xf17ff7779e2aa8aae955d2aba5574aae955d2aba5574aae,
    0xb15d7332962aa8aa6954d2a9a5534aa6954d2a9a5534aa6,
    0x2010200000100000201020000010000020102000001⟩

private theorem plate3_9 : link plate3_At8 plate3_At9 ((Twin.bits 3) >>> 1024) 128=true := by
  decide +kernel

private def plate3_At10 : View := ⟨207,
    0x55de557e77ff77e7efcfdf9fbf3f7e7efcfdf9fbf3f7e7efcfdf,
    0x554a555a52af32a5a54b4a96952d2a5a54b4a96952d2a5a54b4a,
    0x2410600004100000241000000000000024106000041⟩

private theorem plate3_10 : link plate3_At9 plate3_At10 ((Twin.bits 3) >>> 1152) 128=true := by
  decide +kernel

private def plate3_At11 : View := ⟨224,
    0xff757fabbe7e7ea7554eaa9d553aaa7554eaa9d553aaa7554eaa9d55,
    0xd53556aa9a5a5aa35546aa8d551aaa35546aa8d551aaa35546aa8d55,
    0x24000000000000000000000000000000200⟩

private theorem plate3_11 : link plate3_At10 plate3_At11 ((Twin.bits 3) >>> 1280) 128=true := by
  decide +kernel

private def plate3_At12 : View := ⟨241,
    0x1fcf5fbd54fcfbf4ea9d553aaa7554eaa9d553aaa7554eaa9d553aaa7554e,
    0x1ac5579554b4a954aa8d551aaa35546aa8d551aaa35546aa8d551aaa35546,
    0x24000000000000000000000004000000200⟩

private theorem plate3_12 : link plate3_At11 plate3_At12 ((Twin.bits 3) >>> 1408) 128=true := by
  decide +kernel

private def plate3_At13 : View := ⟨257,
    0xfc73bd1573effddf3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1,
    0x5432951532eafd4d2d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0,
    0x500010000000000000000000000000004000000⟩

private theorem plate3_13 : link plate3_At12 plate3_At13 ((Twin.bits 3) >>> 1536) 128=true := by
  decide +kernel

private def plate3_At14 : View := ⟨276,
    0xfefd555efdffefd3aa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d553aaa7554ea,
    0xaead555654aaa552aa35546aa8d551aaa35546aa8d551aaa35546aa8d551aaa35546a,
    0x1000000000000000300000000000000000002000000⟩

private theorem plate3_14 : link plate3_At13 plate3_At14 ((Twin.bits 3) >>> 1664) 128=true := by
  decide +kernel

private def plate3_At15 : View := ⟨299,
    0x3e9dff5ca9eaf3ff9f9f9f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e,
    0x2e94ab54a8aab156969696852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a,
    0x10100000100000005000000000000000500000001⟩

private theorem plate3_15 : link plate3_At14 plate3_At15 ((Twin.bits 3) >>> 1792) 128=true := by
  decide +kernel

private def plate3_At16 : View := ⟨320,
    0xaeeeefffbffb9d3d54f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f,
    0xa66667d69d5995155452d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a14b429685,
    0x10000000100000005000000000000000500000001⟩

private theorem plate3_16 : link plate3_At15 plate3_At16 ((Twin.bits 3) >>> 1920) 128=true := by
  decide +kernel

private def plate3_At17 : View := ⟨340,
    0xffff3dd7fdfddff79ffe39f7f3efe7dfcfbf9f7f3efe7dfcfbf9f7f3efe7dfcfbf9f7f3efe7dfcfbf9f7f,
    0xaabd14d55d5cceb296aa1952d2a5a54b4a96952d2a5a54b4a96952d2a5a54b4a96952d2a5a54b4a96952d,
    0x3000300030000000300030003000000030003000300⟩

private theorem plate3_17 : link plate3_At16 plate3_At17 ((Twin.bits 3) >>> 2048) 128=true := by
  decide +kernel

private def plate3_At18 : View := ⟨358,
    0x2aaf7775cbfdfe2afaf7f7bffff57feaffd5ffabff57feaffd5ffabff57feaffd5ffabff57feaffd5ffabff57f,
    0x2aab33554aacd62aba7575955d553aaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d553a,
    0x1000000014000000140000000000000004000000040⟩

private theorem plate3_18 : link plate3_At17 plate3_At18 ((Twin.bits 3) >>> 2176) 128=true := by
  decide +kernel

private def plate3_At19 : View := ⟨374,
    0x283bcaaafd77ff5eff8eeaa15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb8577,
    0x28194aaaad52ad56aa866aa14cc29985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc2998533,
    0x200010000000000000000000000000002000000⟩

private theorem plate3_19 : link plate3_At18 plate3_At19 ((Twin.bits 3) >>> 2304) 128=true := by
  decide +kernel

private def plate3_At20 : View := ⟨395,
    0x7ff14f5ff173f29d3bbffffaaaabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55,
    0x56b1454eb152d28d19ad5aaaaaaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab555,
    0x1000200000000000100020000000000010002000000⟩

private theorem plate3_20 : link plate3_At19 plate3_At20 ((Twin.bits 3) >>> 2432) 128=true := by
  decide +kernel

private theorem plate3_21 : finalCheck plate3_At20 (train pulse endMark 20) ((Twin.bits 3) >>> 2560) 59=true := by
  decide +kernel

private theorem verified3 : Checked (image Short.mark) (train pulse endMark 20) (Twin.bits 3) 2619 :=
  (Bundle.glue plate3_1
    (Bundle.glue plate3_2
    (Bundle.glue plate3_3
    (Bundle.glue plate3_4
    (Bundle.glue plate3_5
    (Bundle.glue plate3_6
    (Bundle.glue plate3_7
    (Bundle.glue plate3_8
    (Bundle.glue plate3_9
    (Bundle.glue plate3_10
    (Bundle.glue plate3_11
    (Bundle.glue plate3_12
    (Bundle.glue plate3_13
    (Bundle.glue plate3_14
    (Bundle.glue plate3_15
    (Bundle.glue plate3_16
    (Bundle.glue plate3_17
    (Bundle.glue plate3_18
    (Bundle.glue plate3_19
    (Bundle.glue plate3_20
    (endBlock plate3_21)))))))))))))))))))))

theorem card3 : ReadyRecord 3 :=
  checkedRecord Twin.Front3.checked rfl rfl (by decide +kernel) verified3

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
