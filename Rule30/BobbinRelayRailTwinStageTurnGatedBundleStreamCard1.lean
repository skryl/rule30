import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamPlan
import Rule30.BobbinRelayRailTwinFront1

/-!
Record 1 (front increment) returns the full 22-trit rear marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

private def plate1_At1 : View := ⟨34,
    0x3dfcbff97,
    0x3cd4aaa95,
    0x4000400024000000440000000000000004004000200⟩

private theorem plate1_1 : link (image Short.mark) plate1_At1 (Twin.bits 1) 128=true := by
  decide +kernel

private def plate1_At2 : View := ⟨54,
    0x3f7fbff2ffe5ff,
    0x1f569d52aaa555,
    0x1000000010400000100000000000000000000000004⟩

private theorem plate1_2 : link plate1_At1 plate1_At2 ((Twin.bits 1) >>> 128) 128=true := by
  decide +kernel

private def plate1_At3 : View := ⟨72,
    0x7aaaaaaaae955d2aba,
    0x2aaaaaaaa6954d2a9a,
    0x400010000000000000000000000000004000000⟩

private theorem plate1_3 : link plate1_At2 plate1_At3 ((Twin.bits 1) >>> 256) 128=true := by
  decide +kernel

private def plate1_At4 : View := ⟨91,
    0x57bbfbf5f7ffefffdfffbff,
    0x559aa954f2d5e5abcb5796a,
    0x400100014000000040000000000000004001000140⟩

private theorem plate1_4 : link plate1_At3 plate1_At4 ((Twin.bits 1) >>> 384) 128=true := by
  decide +kernel

private def plate1_At5 : View := ⟨110,
    0x2957fffffebbbf777eeefdddfbbb,
    0x2953aaab56a99f533ea67d4cfa99,
    0x200004000000000000000000000000002000040⟩

private theorem plate1_5 : link plate1_At4 plate1_At5 ((Twin.bits 1) >>> 512) 128=true := by
  decide +kernel

private def plate1_At6 : View := ⟨129,
    0x1faaaafeeeaa9d553aaa7554eaa9d553a,
    0x16aaaaba66aa8d551aaa35546aa8d551a,
    0x2030200020300000203020002030000020302000203⟩

private theorem plate1_6 : link plate1_At5 plate1_At6 ((Twin.bits 1) >>> 640) 128=true := by
  decide +kernel

private def plate1_At7 : View := ⟨146,
    0x3ff574abcffbaaa7554eaa9d553aaa7554eaa,
    0x355534aac559aaa35546aa8d551aaa35546aa,
    0x4000600024000000440000000000000004006000200⟩

private theorem plate1_7 : link plate1_At6 plate1_At7 ((Twin.bits 1) >>> 768) 128=true := by
  decide +kernel

private def plate1_At8 : View := ⟨167,
    0x7fc57ffebfbbbbef77deefbddf7bbef77deefbddf7,
    0x3ac53ad6ab9999a7334e669ccd399a7334e669ccd3,
    0x1440000010400000140000000000000004400000004⟩

private theorem plate1_8 : link plate1_At7 plate1_At8 ((Twin.bits 1) >>> 896) 128=true := by
  decide +kernel

private def plate1_At9 : View := ⟨189,
    0x1fffe28f43f74fefffdfffbfff7ffefffdfffbfff7ffefff,
    0xaafa28542d34565aacb5596ab2d565aacb5596ab2d565aa,
    0x5450500054500000545000000000000054505000545⟩

private theorem plate1_9 : link plate1_At8 plate1_At9 ((Twin.bits 1) >>> 1024) 128=true := by
  decide +kernel

private def plate1_At10 : View := ⟨202,
    0x3eeeef77caaaaaaa9d553aaa7554eaa9d553aaa7554eaa9d553,
    0x1e666b534aaaaaaa8d551aaa35546aa8d551aaa35546aa8d551,
    0x40000010400000100000000000000000400000000⟩

private theorem plate1_10 : link plate1_At9 plate1_At10 ((Twin.bits 1) >>> 1152) 128=true := by
  decide +kernel

private def plate1_At11 : View := ⟨217,
    0x1ae73fa777fdd553aaa7554eaa9d553aaa7554eaa9d553aaa7554ea,
    0x1aa52aa332acd551aaa35546aa8d551aaa35546aa8d551aaa35546a,
    0x200000000000040000000000000000000000200⟩

private theorem plate1_11 : link plate1_At10 plate1_At11 ((Twin.bits 1) >>> 1280) 128=true := by
  decide +kernel

private def plate1_At12 : View := ⟨237,
    0x57c73aa777ee957cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f,
    0x53432aa332a69534be697cd2f9a5f34be697cd2f9a5f34be697cd2f9a5f,
    0x410500010100000141000000000000004104000001⟩

private theorem plate1_12 : link plate1_At11 plate1_At12 ((Twin.bits 1) >>> 1408) 128=true := by
  decide +kernel

private def plate1_At13 : View := ⟨250,
    0x3f815d7bff7f7f77deefbddf7bbef77deefbddf7bbef77deefbddf7bbef77de,
    0x2a814d59575757334e669ccd399a7334e669ccd399a7334e669ccd399a7334e,
    0x200000000000000000000000000000000000100⟩

private theorem plate1_13 : link plate1_At12 plate1_At13 ((Twin.bits 1) >>> 1536) 128=true := by
  decide +kernel

private def plate1_At14 : View := ⟨264,
    0xefff9fe2bdffffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ff,
    0xa5aa97a2ad55559aab35566aacd559aab35566aacd559aab35566aacd559aab355,
    0x1000200030000000300000000000000000002000300⟩

private theorem plate1_14 : link plate1_At13 plate1_At14 ((Twin.bits 1) >>> 1664) 128=true := by
  decide +kernel

private def plate1_At15 : View := ⟨282,
    0x3fe9eaef4f4fd55553aaa7554eaa9d553aaa7554eaa9d553aaa7554eaa9d553aaa7554e,
    0x2aa8aaa54545d55551aaa35546aa8d551aaa35546aa8d551aaa35546aa8d551aaa35546,
    0x3330333033300000333033303330000033303330333⟩

private theorem plate1_15 : link plate1_At14 plate1_At15 ((Twin.bits 1) >>> 1792) 128=true := by
  decide +kernel

private def plate1_At16 : View := ⟨297,
    0x1cfcf7fc57cabe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7,
    0xcb4b2ac534a9a5f34be697cd2f9a5f34be697cd2f9a5f34be697cd2f9a5f34be697cd2f9a5,
    0x400000000100000040000000000000000100000000⟩

private theorem plate1_16 : link plate1_At15 plate1_At16 ((Twin.bits 1) >>> 1920) 128=true := by
  decide +kernel

private def plate1_At17 : View := ⟨314,
    0x15ddddde9eefff3efe7dfcfbf9f7f3efe7dfcfbf9f7f3efe7dfcfbf9f7f3efe7dfcfbf9f7f3efe7,
    0x14ccccca8a65ab2a5a54b4a96952d2a5a54b4a96952d2a5a54b4a96952d2a5a54b4a96952d2a5a5,
    0x50000000000000000000000000000000100000000⟩

private theorem plate1_17 : link plate1_At16 plate1_At17 ((Twin.bits 1) >>> 2048) 128=true := by
  decide +kernel

private def plate1_At18 : View := ⟨331,
    0x7f3fbef77fef9fbae3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7b,
    0x552b9a732d66969a62ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc59,
    0x3000200030000000300020003000000030002000300⟩

private theorem plate1_18 : link plate1_At17 plate1_At18 ((Twin.bits 1) >>> 2176) 128=true := by
  decide +kernel

private def plate1_At19 : View := ⟨349,
    0x17f3dfffbfeff9f7e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf,
    0x15d2d6aa956aa952a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95,
    0x5400500014000000540000000000000054005000140⟩

private theorem plate1_19 : link plate1_At18 plate1_At19 ((Twin.bits 1) >>> 2304) 128=true := by
  decide +kernel

private def plate1_At20 : View := ⟨365,
    0x1ffcfcffffffd5555faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd55,
    0xeb4b4b56ad5555556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab555,
    0x10000000000000000000000004000000000⟩

private theorem plate1_20 : link plate1_At19 plate1_At20 ((Twin.bits 1) >>> 2432) 128=true := by
  decide +kernel

private theorem plate1_21 : finalCheck plate1_At20 (train pulse endMark 21) ((Twin.bits 1) >>> 2560) 59=true := by
  decide +kernel

private theorem verified1 : Checked (image Short.mark) (train pulse endMark 21) (Twin.bits 1) 2619 :=
  (Bundle.glue plate1_1
    (Bundle.glue plate1_2
    (Bundle.glue plate1_3
    (Bundle.glue plate1_4
    (Bundle.glue plate1_5
    (Bundle.glue plate1_6
    (Bundle.glue plate1_7
    (Bundle.glue plate1_8
    (Bundle.glue plate1_9
    (Bundle.glue plate1_10
    (Bundle.glue plate1_11
    (Bundle.glue plate1_12
    (Bundle.glue plate1_13
    (Bundle.glue plate1_14
    (Bundle.glue plate1_15
    (Bundle.glue plate1_16
    (Bundle.glue plate1_17
    (Bundle.glue plate1_18
    (Bundle.glue plate1_19
    (Bundle.glue plate1_20
    (endBlock plate1_21)))))))))))))))))))))

theorem card1 : ReadyRecord 1 :=
  checkedRecord Twin.Front1.checked rfl rfl (by decide +kernel) verified1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
