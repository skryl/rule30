import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamPlan
import Rule30.BobbinRelayRailTwinFront0

/-!
Record 0 (front decrement) returns the full 22-trit rear marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

private def plate0_At1 : View := ⟨34,
    0x3dfcbff97,
    0x3cd4aaa95,
    0x4000400024000000440000000000000004004000200⟩

private theorem plate0_1 : link (image Short.mark) plate0_At1 (Twin.bits 0) 128=true := by
  decide +kernel

private def plate0_At2 : View := ⟨57,
    0x17bf0fd71eee3dd,
    0x15950b5316662cc,
    0x5000500010000000500000000000000000004000100⟩

private theorem plate0_2 : link plate0_At1 plate0_At2 ((Twin.bits 0) >>> 128) 128=true := by
  decide +kernel

private def plate0_At3 : View := ⟨67,
    0x3fbbf5dc2bb85770a,
    0x2b9954cc29985330a,
    0x100000000000000000000000000000004000000⟩

private theorem plate0_3 : link plate0_At2 plate0_At3 ((Twin.bits 0) >>> 256) 128=true := by
  decide +kernel

private def plate0_At4 : View := ⟨90,
    0x3f2efd3d38f771eee3ddc7b,
    0x2d2a551518b3316662ccc59,
    0x3010300030100000301030003010000030103000301⟩

private theorem plate0_4 : link plate0_At3 plate0_At4 ((Twin.bits 0) >>> 384) 128=true := by
  decide +kernel

private def plate0_At5 : View := ⟨115,
    0x73d38aeff5fbbbf777eeefdddfbbb,
    0x51518a6ad4fa99f533ea67d4cfa99,
    0x4020600004200000442000000000000004204000042⟩

private theorem plate0_5 : link plate0_At4 plate0_At5 ((Twin.bits 0) >>> 512) 128=true := by
  decide +kernel

private def plate0_At6 : View := ⟨133,
    0x1d7f3d7bd54aae955d2aba5574aae955d2,
    0x155d2d59554aa6954d2a9a5534aa6954d2,
    0x10200000000000001020000000000000102⟩

private theorem plate0_6 : link plate0_At5 plate0_At6 ((Twin.bits 0) >>> 640) 128=true := by
  decide +kernel

private def plate0_At7 : View := ⟨156,
    0xbbef4f3eabfff8e7f1cfe39fc73f8e7f1cfe39f,
    0x99e5452eaaaea86550caa195432a86550caa195,
    0x2400200004000000240000000000000004002000040⟩

private theorem plate0_7 : link plate0_At6 plate0_At7 ((Twin.bits 0) >>> 768) 128=true := by
  decide +kernel

private def plate0_At8 : View := ⟨174,
    0x2aaaafe7a7fd770aee15dc2bb85770aee15dc2bb8577,
    0x2aaaaba5a555330a6614cc29985330a6614cc2998533,
    0x100014000000040000000000000000000000000⟩

private theorem plate0_8 : link plate0_At7 plate0_At8 ((Twin.bits 0) >>> 896) 128=true := by
  decide +kernel

private def plate0_At9 : View := ⟨194,
    0x2e7e28f57fbbef73fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe,
    0x265a285557a9a732baa5754aea95d52baa5754aea95d52baa,
    0x4000000040000000000000000000000100⟩

private theorem plate0_9 : link plate0_At8 plate0_At9 ((Twin.bits 0) >>> 1024) 128=true := by
  decide +kernel

private def plate0_At10 : View := ⟨213,
    0x1f3ffcf53e2fc57eeefdddfbbbf777eeefdddfbbbf777eeefdddfb,
    0xd2bac55162b453ea67d4cfa99f533ea67d4cfa99f533ea67d4cfa,
    0x1040100000400000100000000000000000400000004⟩

private theorem plate0_10 : link plate0_At9 plate0_At10 ((Twin.bits 0) >>> 1152) 128=true := by
  decide +kernel

private def plate0_At11 : View := ⟨230,
    0x3bbbd54f7a7efe9ff9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7,
    0x2999554b2a2a5a8aa95d52baa5754aea95d52baa5754aea95d52baa575,
    0x30200010200000003020001020000000302000102⟩

private theorem plate0_11 : link plate0_At10 plate0_At11 ((Twin.bits 0) >>> 1280) 128=true := by
  decide +kernel

private def plate0_At12 : View := ⟨245,
    0x7f3ffbfdff5557dfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdf,
    0x2b2d7abd575553cb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb,
    0x50000010000000005000000000000000500000000⟩

private theorem plate0_12 : link plate0_At11 plate0_At12 ((Twin.bits 0) >>> 1408) 128=true := by
  decide +kernel

private def plate0_At13 : View := ⟨261,
    0x11d55debffffe9d555d2aba5574aae955d2aba5574aae955d2aba5574aae955d2a,
    0x10d554aaaaaaa95554d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a,
    0x200000000000040000000000000000000000000⟩

private theorem plate0_13 : link plate0_At12 plate0_At13 ((Twin.bits 0) >>> 1536) 128=true := by
  decide +kernel

private def plate0_At14 : View := ⟨286,
    0x3f3fffafff5d43f74fefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffb,
    0x2b16abaaab5542d34565aacb5596ab2d565aacb5596ab2d565aacb5596ab2d565aacb559,
    0x6400600000000000640000000000000004006000000⟩

private theorem plate0_14 : link plate0_At13 plate0_At14 ((Twin.bits 0) >>> 1664) 128=true := by
  decide +kernel

private def plate0_At15 : View := ⟨302,
    0x157de75fd77eaae7ffaaae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5,
    0x155d6555d52aaa65abaaa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5,
    0x40100010400000000000000000000000400000004⟩

private theorem plate0_15 : link plate0_At14 plate0_At15 ((Twin.bits 0) >>> 1792) 128=true := by
  decide +kernel

private def plate0_At16 : View := ⟨321,
    0x1cff557bffbffe0af7fffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ff,
    0x14b55539d7aaea0ab555566aacd559aab35566aacd559aab35566aacd559aab35566aacd559aab355,
    0x4420600004200000442000000000000004204000042⟩

private theorem plate0_16 : link plate0_At15 plate0_At16 ((Twin.bits 0) >>> 1920) 128=true := by
  decide +kernel

private def plate0_At17 : View := ⟨341,
    0x155ff3f5cffffd55efbfe2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc5,
    0x1556b1754baeb554e695629ac5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac5,
    0x200030000000000000000000000000002000300⟩

private theorem plate0_17 : link plate0_At16 plate0_At17 ((Twin.bits 0) >>> 2048) 128=true := by
  decide +kernel

private def plate0_At18 : View := ⟨361,
    0xfdffeaeaff3d4fff7a3d7c79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1,
    0xbceaeaaabd1545552a1534296852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0a5a14b4296852d0,
    0x40100000000000004000000000000000400000000⟩

private theorem plate0_18 : link plate0_At17 plate0_At18 ((Twin.bits 0) >>> 2176) 128=true := by
  decide +kernel

private def plate0_At19 : View := ⟨377,
    0xfcffffffefbe7feff550aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb8577,
    0xb4ad5555659a5aead550a6614cc29985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc2998533,
    0x5000500010000000500000000000000000004000100⟩

private theorem plate0_19 : link plate0_At18 plate0_At19 ((Twin.bits 0) >>> 2304) 128=true := by
  decide +kernel

private def plate0_At20 : View := ⟨394,
    0x22fdeef3f3f29eebfffd5555faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55,
    0x22bce652d2d28a6aad5555556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab555,
    0x2000300014000000240000000000000000000000000⟩

private theorem plate0_20 : link plate0_At19 plate0_At20 ((Twin.bits 0) >>> 2432) 128=true := by
  decide +kernel

private theorem plate0_21 : finalCheck plate0_At20 (train pulse endMark 21) ((Twin.bits 0) >>> 2560) 59=true := by
  decide +kernel

private theorem verified0 : Checked (image Short.mark) (train pulse endMark 21) (Twin.bits 0) 2619 :=
  (Bundle.glue plate0_1
    (Bundle.glue plate0_2
    (Bundle.glue plate0_3
    (Bundle.glue plate0_4
    (Bundle.glue plate0_5
    (Bundle.glue plate0_6
    (Bundle.glue plate0_7
    (Bundle.glue plate0_8
    (Bundle.glue plate0_9
    (Bundle.glue plate0_10
    (Bundle.glue plate0_11
    (Bundle.glue plate0_12
    (Bundle.glue plate0_13
    (Bundle.glue plate0_14
    (Bundle.glue plate0_15
    (Bundle.glue plate0_16
    (Bundle.glue plate0_17
    (Bundle.glue plate0_18
    (Bundle.glue plate0_19
    (Bundle.glue plate0_20
    (endBlock plate0_21)))))))))))))))))))))

theorem card0 : ReadyRecord 0 :=
  checkedRecord Twin.Front0.checked rfl rfl (by decide +kernel) verified0

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
