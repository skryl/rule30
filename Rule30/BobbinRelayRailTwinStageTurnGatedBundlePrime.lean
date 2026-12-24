import Rule30.BobbinRelayRailTwinStageTurnGatedBundleMid

/-!
Two final copies of the existing return record extend the rear marker
from twenty-two trits to one hundred and thirty. The front and rear
gains on those copies are unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

def long := digits "2221022102020002121212122102221212022212120222121202221212121021202020202210020212212002020200212122212122121021221020202022212121"

private def stretchAt1 : View := ⟨83,
    0x3fff2a7e5ffff0f5f9eaf,
    0x2b552a2a55555054e8aa7,
    0x4000500010000000500000000000000000004000000⟩

private theorem stretch1 : link (image mid) stretchAt1 Turn.nextBits 128=true := by
  decide +kernel

private def stretchAt2 : View := ⟨104,
    0x51ebfe3f3fe2fee9eaeefff3dd,
    0x50a9d62d2d62aa68aa667552cc,
    0x450000000500000045000000000000004500000005⟩

private theorem stretch2 : link stretchAt1 stretchAt2 (Turn.nextBits >>> 128) 128=true := by
  decide +kernel

private def stretchAt3 : View := ⟨122,
    0x3f7ff2fff554fdd77bf3dd77e2efc5d,
    0x2b2ad2aab554b4d33ad14d52a2a5454,
    0x7410600034100000741060003410000074106000341⟩

private theorem stretch3 : link stretchAt2 stretchAt3 (Turn.nextBits >>> 256) 128=true := by
  decide +kernel

private def stretchAt4 : View := ⟨142,
    0x2aa9de82af3d3fbdfdefdf9fbf3f7e7efcfd,
    0x2aa94a82ab152b9cf4eb4a96952d2a5a54b4,
    0x3030300030300000303000000000000030303000303⟩

private theorem stretch4 : link stretchAt3 stretchAt4 (Turn.nextBits >>> 384) 128=true := by
  decide +kernel

private def stretchAt5 : View := ⟨161,
    0x17ffdffee953efddf77715ff3bfe77fceff9dff3b,
    0x1555d6aa695167d4d33314eb19d633ac6758ceb19,
    0x500014000000000000000000000000004000040⟩

private theorem stretch5 : link stretchAt4 stretchAt5 (Turn.nextBits >>> 512) 128=true := by
  decide +kernel

private def stretchAt6 : View := ⟨182,
    0x3fefffffbd3fdfbafcaff553aaa7554eaa9d553aaa7554,
    0x2aeabd55952b4a9ab4a75551aaa35546aa8d551aaa3554,
    0x3020300030200000302030003020000030203000302⟩

private theorem stretch6 : link stretchAt5 stretchAt6 (Turn.nextBits >>> 640) 128=true := by
  decide +kernel

private def stretchAt7 : View := ⟨201,
    0x1f8effa75555ef7fbbbfe2b9cfd39fa73f4e7e9cfd39fa73f4e,
    0x1586aaa35554eb55999d62994b5296a52d4a5a94b5296a52d4a,
    0x6400600064000000640000000000000064006000640⟩

private theorem stretch7 : link stretchAt6 stretchAt7 (Turn.nextBits >>> 768) 128=true := by
  decide +kernel

private def stretchAt8 : View := ⟨220,
    0xff95ddddfffddc73ca950fe7fa2efc5df8bbf177e2efc5df8bbf177,
    0xaa94ccccaaaccc314a9505656a2a5454a8a95152a2a5454a8a95152,
    0x20000004200000040000000000000004000000002⟩

private theorem stretch8 : link stretchAt7 stretchAt8 (Turn.nextBits >>> 896) 128=true := by
  decide +kernel

private def stretchAt9 : View := ⟨236,
    0xf15ffbefff395dffaaabf7bffffff7ffefffdfffbfff7ffefffdfffbfff,
    0xb14ebaeb55294caaaaaaf395556af2d5e5abcb5796af2d5e5abcb5796af,
    0x200000100000201000000000000000102000001⟩

private theorem stretch9 : link stretchAt8 stretchAt9 (Turn.nextBits >>> 1024) 128=true := by
  decide +kernel

private def stretchAt10 : View := ⟨258,
    0x3fffbd77ffff777773d17fddcf3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cf,
    0x3aabad3555d7333331515accc52d0a5a14b4296852d0a5a14b4296852d0a5a14b,
    0x4020400000000000400000000000000000204000000⟩

private theorem stretch10 : link stretchAt9 stretchAt10 (Turn.nextBits >>> 1152) 128=true := by
  decide +kernel

private def stretchAt11 : View := ⟨277,
    0x1dd779fafeffc55fffd3bbbf5dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15,
    0xcd3296aae7ac555555299954cc29985330a6614cc29985330a6614cc29985330a6614,
    0x5450500014500000545000000000000004505000145⟩

private theorem stretch11 : link stretchAt10 stretchAt11 (Turn.nextBits >>> 1280) 128=true := by
  decide +kernel

private def stretchAt12 : View := ⟨296,
    0xbf3ffd5f7faf7fbf4e757defbdcfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfe,
    0x9d2d55575aa72a9546555d669ccaea95d52baa5754aea95d52baa5754aea95d52baa5754ae,
    0x4000400014000000400000000000000000004000140⟩

private theorem stretch12 : link stretchAt11 stretchAt12 (Turn.nextBits >>> 1408) 128=true := by
  decide +kernel

private def stretchAt13 : View := ⟨316,
    0xf5dffe9d7e9fa72afdf3d79ddfebd3fbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbff,
    0x74caaa955a8aa52abcd2d58cd6a9d1596ab2d565aacb5596ab2d565aacb5596ab2d565aacb5596a,
    0x1400100014400000144000000000000004400000044⟩

private theorem stretch13 : link stretchAt12 stretchAt13 (Turn.nextBits >>> 1536) 128=true := by
  decide +kernel

private def stretchAt14 : View := ⟨331,
    0x73bff77777afddd77e3a5fcfcfcfefcfdf9fbf3f7e7efcfdf9fbf3f7e7efcfdf9fbf3f7e7efcfdf9fbf,
    0x329d533332abccd3561a574b4b4aeac5d58bab17562eac5d58bab17562eac5d58bab17562eac5d58bab,
    0x1450100010500000145000000000000004501000105⟩

private theorem stretch14 : link stretchAt13 stretchAt14 (Turn.nextBits >>> 1664) 128=true := by
  decide +kernel

private def stretchAt15 : View := ⟨345,
    0x1d77f1774abb8fcfd547957715c57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc,
    0x1552b1534a998b4b5542953314c5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac,
    0x1000200000000000100000000000000000000000000⟩

private theorem stretch15 : link stretchAt14 stretchAt15 (Turn.nextBits >>> 1792) 128=true := by
  decide +kernel

private def stretchAt16 : View := ⟨365,
    0x1f8a97efcf4ffafebff3df0febbbfd0faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50f,
    0x158a956745455aaa9d514d056a9ab50baa17542ea85d50baa17542ea85d50baa17542ea85d50baa17542ea85d50b,
    0x6400600024000000640000000000000004006000240⟩

private theorem stretch16 : link stretchAt15 stretchAt16 (Turn.nextBits >>> 1920) 128=true := by
  decide +kernel

private def stretchAt17 : View := ⟨387,
    0x7ffff3deeffbf3fd7af77ffe3a7fbbffff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ff,
    0x5555514e6759d1555a732aaa1a5699abd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757a,
    0x2030200020300000203020002030000020302000203⟩

private theorem stretch17 : link stretchAt16 stretchAt17 (Turn.nextBits >>> 2048) 128=true := by
  decide +kernel

private def stretchAt18 : View := ⟨402,
    0x3fd3ffff775773faefd5efe39fe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ff,
    0x2ad2d56b335332ba655565a195a2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516a,
    0x20200004200000000000000000000004002000002⟩

private theorem stretch18 : link stretchAt17 stretchAt18 (Turn.nextBits >>> 2176) 128=true := by
  decide +kernel

private def stretchAt19 : View := ⟨418,
    0x3ba7bbbff94f75de79ffd57777ebb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb8,
    0x19a599956945354a296ad53332a9985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc2998,
    0x5450500014500000545000000000000004505000145⟩

private theorem stretch19 : link stretchAt18 stretchAt19 (Turn.nextBits >>> 2304) 128=true := by
  decide +kernel

private def stretchAt20 : View := ⟨435,
    0x5ffaaabfeeff2a7a7bf1ceafbdf7b9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3,
    0x55aaaaafea552a5a5950caabacd3995d52baa5754aea95d52baa5754aea95d52baa5754aea95d52baa5754aea95d52baa5754aea95d52,
    0x400400014000000040000000000000004004000140⟩

private theorem stretch20 : link stretchAt19 stretchAt20 (Turn.nextBits >>> 2432) 128=true := by
  decide +kernel

private def stretchAt21 : View := ⟨457,
    0x1ff4554fbfbbbbbf7fffaafffe2bfffffff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffef,
    0x155455459599999f3555aab5562aaaaaaaf2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5,
    0x4420600000200000442000000000000004206000002⟩

private theorem stretch21 : link stretchAt20 stretchAt21 (Turn.nextBits >>> 2560) 128=true := by
  decide +kernel

private def stretchAt22 : View := ⟨472,
    0x77fcff454e7ff7f2afbcf777777affe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2,
    0x3554b545465af352aa94b333332aaaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552,
    0x401000000000000000000000000⟩

private theorem stretch22 : link stretchAt21 stretchAt22 (Turn.nextBits >>> 2688) 128=true := by
  decide +kernel

private def stretchAt23 : View := ⟨499,
    0x6ff74f4f4f45f9f7f5eef7ff7ff7e3f5c7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7b,
    0x66b5454545456952d56675ab2d72a2d4c5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc59,
    0x4020600000000000402000000000000000206000000⟩

private theorem stretch23 : link stretchAt22 stretchAt23 (Turn.nextBits >>> 2816) 128=true := by
  decide +kernel

private def stretchAt24 : View := ⟨517,
    0x1ff1ebffbfeabbff5f9f97e9eb97ff95ffcfffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdf,
    0x1550aaebaaeaa9554e9695a8aa955e94facaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5,
    0x7770777077700000777077707770000077707770777⟩

private theorem stretch24 : link stretchAt23 stretchAt24 (Turn.nextBits >>> 2944) 128=true := by
  decide +kernel

private def stretchAt25 : View := ⟨535,
    0x3f2ffa7abb9deff7ffbfbfafffffffdfff74aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2,
    0x2d2aaa2a998ceaf56bababab555eaacb5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2,
    0x100000000000100000000000000000400000000⟩

private theorem stretch25 : link stretchAt24 stretchAt25 (Turn.nextBits >>> 3072) 128=true := by
  decide +kernel

private def stretchAt26 : View := ⟨554,
    0x2fff5ffc39d39ddd5d7efff9cfbff9fffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffe,
    0x27554eac19518ccd555e6b58cbabe8b55e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e,
    0x1000000014000000100000000000000000000000100⟩

private theorem stretch26 : link stretchAt25 stretchAt26 (Turn.nextBits >>> 3200) 128=true := by
  decide +kernel

private def stretchAt27 : View := ⟨576,
    0xe3bbf7bffff4fd39d5dfef7fbffef9fe8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177,
    0xa19953955554b51954d5a735955e695a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152,
    0x200000000000040000000000000004002000000⟩

private theorem stretch27 : link stretchAt26 stretchAt27 (Turn.nextBits >>> 3328) 128=true := by
  decide +kernel

private theorem stretch28 : finalCheck stretchAt27 (train pulse long 30) (Turn.nextBits >>> 3456) 37=true := by
  decide +kernel

private theorem oneTest : Checked (image mid) (train pulse long 30) Turn.nextBits 3493 :=
  (Bundle.glue stretch1
    (Bundle.glue stretch2
    (Bundle.glue stretch3
    (Bundle.glue stretch4
    (Bundle.glue stretch5
    (Bundle.glue stretch6
    (Bundle.glue stretch7
    (Bundle.glue stretch8
    (Bundle.glue stretch9
    (Bundle.glue stretch10
    (Bundle.glue stretch11
    (Bundle.glue stretch12
    (Bundle.glue stretch13
    (Bundle.glue stretch14
    (Bundle.glue stretch15
    (Bundle.glue stretch16
    (Bundle.glue stretch17
    (Bundle.glue stretch18
    (Bundle.glue stretch19
    (Bundle.glue stretch20
    (Bundle.glue stretch21
    (Bundle.glue stretch22
    (Bundle.glue stretch23
    (Bundle.glue stretch24
    (Bundle.glue stretch25
    (Bundle.glue stretch26
    (Bundle.glue stretch27
    (endBlock stretch28))))))))))))))))))))))))))))

variable {x : Tape} {n j : Nat}

theorem extended (h : At x n (train pulse mid j)) (w : Window x n 3493 Turn.after) :
    At x (n+3493) (train pulse long (j+30)) := certifiedTrain same oneTest h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
