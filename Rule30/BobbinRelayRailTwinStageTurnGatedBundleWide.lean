import Rule30.BobbinRelayRailTwinStageTurnGatedBundlePrime

/-!
A third turn record grows the forced rear to 180 trits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

def wide := digits "222102210202000212121212210222121202221212022212120222121212102120202020221002021221200202020021212221212212102122102020202221212102121202210202210212020021210221212121212121210212"

private def openWideAt1 : View := ⟨148,
    0x7ffefdeaafef9fbfbfff2a7e5ffff0f5f9eaf,
    0x555e74eaabe68babab552a2a55555054e8aa7,
    0x40100000000000104000000000000000400000000⟩

private theorem openWide1 : link (image long) openWideAt1 Turn.nextBits 128=true := by
  decide +kernel

private def openWideAt2 : View := ⟨165,
    0x1eeffff7a7baeff551ebfe3f3fe2fee9eaeefff3dd,
    0x166ab552a29a6ad550a9d62d2d62aa68aa667552cc,
    0x200010000000200000000000000000000000000⟩

private theorem openWide2 : link openWideAt1 openWideAt2 (Turn.nextBits >>> 128) 128=true := by
  decide +kernel

private def openWideAt3 : View := ⟨186,
    0x15757dfbf95fff0fff7ff2fff554fdd77bf3dd77e2efc5d,
    0x15555d59a94fab0bab2ad2aab554b4d33ad14d52a2a5454,
    0x40100010000000004000000000000000401000100⟩

private theorem openWide3 : link openWideAt2 openWideAt3 (Turn.nextBits >>> 256) 128=true := by
  decide +kernel

private def openWideAt4 : View := ⟨211,
    0x7ff5dc53d3fbefe952aa9de82af3d3fbdfdefdf9fbf3f7e7efcfd,
    0x5554cc5152b9a5a952aa94a82ab152b9cf4eb4a96952d2a5a54b4,
    0x400200024000000040000000000000004002000240⟩

private theorem openWide4 : link openWideAt3 openWideAt4 (Turn.nextBits >>> 384) 128=true := by
  decide +kernel

private def openWideAt5 : View := ⟨231,
    0x7aaaaf7faa7e8e7fc77ffdffee953efddf77715ff3bfe77fceff9dff3b,
    0x2aaaa75aaa2a865543555d6aa695167d4d33314eb19d633ac6758ceb19,
    0x5410400010100000541000000000000054104000101⟩

private theorem openWide5 : link openWideAt4 openWideAt5 (Turn.nextBits >>> 512) 128=true := by
  decide +kernel

private def openWideAt6 : View := ⟨244,
    0xf7ffffee957bff7ffefffffbd3fdfbafcaff553aaa7554eaa9d553aaa7554,
    0x75aaaaa695596b2aaeabd55952b4a9ab4a75551aaa35546aa8d551aaa3554,
    0x1400000000000000140000000000000004000000000⟩

private theorem openWide6 : link openWideAt5 openWideAt6 (Turn.nextBits >>> 640) 128=true := by
  decide +kernel

private def openWideAt7 : View := ⟨258,
    0x15ef5dddd55fe9ff8effa75555ef7fbbbfe2b9cfd39fa73f4e7e9cfd39fa73f4e,
    0x14eb4cccd555a8b586aaa35554eb55999d62994b5296a52d4a5a94b5296a52d4a,
    0x40100010000000004000000000000000401000100⟩

private theorem openWide7 : link openWideAt6 openWideAt7 (Turn.nextBits >>> 768) 128=true := by
  decide +kernel

private def openWideAt8 : View := ⟨282,
    0x1fe9f8eef57ffcffff95ddddfffddc73ca950fe7fa2efc5df8bbf177e2efc5df8bbf177,
    0x16a96866555ab4b5aa94ccccaaaccc314a9505656a2a5454a8a95152a2a5454a8a95152,
    0x5000500010000000504000000000000000404000100⟩

private theorem openWide8 : link openWideAt7 openWideAt8 (Turn.nextBits >>> 896) 128=true := by
  decide +kernel

private def openWideAt9 : View := ⟨305,
    0xabfbfbfbffd753ffcf15ffbefff395dffaaabf7bffffff7ffefffdfffbfff7ffefffdfffbfff,
    0xaababab9555551554b14ebaeb55294caaaaaaf395556af2d5e5abcb5796af2d5e5abcb5796af,
    0x40100010000000004000000000000000401000100⟩

private theorem openWide9 : link openWideAt8 openWideAt9 (Turn.nextBits >>> 1024) 128=true := by
  decide +kernel

private def openWideAt10 : View := ⟨325,
    0x177f9fabb8abffbff7fffbd77ffff777773d17fddcf3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cf,
    0x13568aa998aaabaaf3aabad3555d7333331515accc52d0a5a14b4296852d0a5a14b4296852d0a5a14b,
    0x3000200010000000300000000000000000002000100⟩

private theorem openWide10 : link openWideAt9 openWideAt10 (Turn.nextBits >>> 1152) 128=true := by
  decide +kernel

private def openWideAt11 : View := ⟨341,
    0x1f0f5fffd55dfa7fddd779fafeffc55fffd3bbbf5dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15,
    0x15054eaad554aa5accd3296aae7ac555555299954cc29985330a6614cc29985330a6614cc29985330a6614,
    0x600000000000000000000000000000004000000⟩

private theorem openWide11 : link openWideAt10 openWideAt11 (Turn.nextBits >>> 1280) 128=true := by
  decide +kernel

private def openWideAt12 : View := ⟨356,
    0xfffff9eeeff8fcabf3ffd5f7faf7fbf4e757defbdcfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfe,
    0xaab569666758b4a9d2d55575aa72a9546555d669ccaea95d52baa5754aea95d52baa5754aea95d52baa5754ae,
    0x4000000000000000000000000002000000⟩

private theorem openWide12 : link openWideAt11 openWideAt12 (Turn.nextBits >>> 1408) 128=true := by
  decide +kernel

private def openWideAt13 : View := ⟨373,
    0xe9fa73afdf3f2af5dffe9d7e9fa72afdf3d79ddfebd3fbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbff,
    0xa96a52abcd2d2a74caaa955a8aa52abcd2d58cd6a9d1596ab2d565aacb5596ab2d565aacb5596ab2d565aacb5596a,
    0x4000500010000000500000000000000000004000000⟩

private theorem openWide13 : link openWideAt12 openWideAt13 (Turn.nextBits >>> 1536) 128=true := by
  decide +kernel

private def openWideAt14 : View := ⟨394,
    0x3fbf39f97f4f2fdd73bff77777afddd77e3a5fcfcfcfefcfdf9fbf3f7e7efcfdf9fbf3f7e7efcfdf9fbf3f7e7efcfdf9fbf,
    0x3595296955452b4d329d533332abccd3561a574b4b4aeac5d58bab17562eac5d58bab17562eac5d58bab17562eac5d58bab,
    0x200024000000040000000000000000000000200⟩

private theorem openWide14 : link openWideAt13 openWideAt14 (Turn.nextBits >>> 1664) 128=true := by
  decide +kernel

private def openWideAt15 : View := ⟨406,
    0x2a8fee75fbaafcfdd77f1774abb8fcfd547957715c57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc,
    0x2a85665569aa745d552b1534a998b4b5542953314c5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac,
    0x1000500014000000140000000000000004004000140⟩

private theorem openWide15 : link openWideAt14 openWideAt15 (Turn.nextBits >>> 1792) 128=true := by
  decide +kernel

private def openWideAt16 : View := ⟨423,
    0x5fdceeffff7fffff8a97efcf4ffafebff3df0febbbfd0faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50f,
    0x55cc66557f556af58a956745455aaa9d514d056a9ab50baa17542ea85d50baa17542ea85d50baa17542ea85d50baa17542ea85d50b,
    0x5000400010000000500000000000000000004000000⟩

private theorem openWide16 : link openWideAt15 openWideAt16 (Turn.nextBits >>> 1920) 128=true := by
  decide +kernel

private def openWideAt17 : View := ⟨440,
    0xba5575555ffaefffff3deeffbf3fd7af77ffe3a7fbbffff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ff,
    0x9a55355555aaa5555514e6759d1555a732aaa1a5699abd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757a,
    0x2000200024000000240000000000000004002000240⟩

private theorem openWide17 : link openWideAt16 openWideAt17 (Turn.nextBits >>> 2048) 128=true := by
  decide +kernel

private def openWideAt18 : View := ⟨456,
    0xe7e9ddceffbffffd3ffff775773faefd5efe39fe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ff,
    0xa5a8ccca7596aaad2d56b335332ba655565a195a2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516a,
    0x420000004200000042000000000000004200000042⟩

private theorem openWide18 : link openWideAt17 openWideAt18 (Turn.nextBits >>> 2176) 128=true := by
  decide +kernel

private def openWideAt19 : View := ⟨471,
    0x2afff9ef2fffc7ba7bbbff94f75de79ffd57777ebb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb8,
    0x2aad69652aaac59a599956945354a296ad53332a9985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc2998,
    0x40100010000000004000000000000000401000100⟩

private theorem openWide19 : link openWideAt18 openWideAt19 (Turn.nextBits >>> 2304) 128=true := by
  decide +kernel

private def openWideAt20 : View := ⟨491,
    0x4fffffff97ffefdffaaabfeeff2a7a7bf1ceafbdf7b9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3,
    0x45aaaaaa9555e5d5aaaaafea552a5a5950caabacd3995d52baa5754aea95d52baa5754aea95d52baa5754aea95d52baa5754aea95d52baa5754aea95d52,
    0x2000100014000000240000000000000000000000040⟩

private theorem openWide20 : link openWideAt19 openWideAt20 (Turn.nextBits >>> 2432) 128=true := by
  decide +kernel

private def openWideAt21 : View := ⟨507,
    0x7ebb8777efeefff4554fbfbbbbbf7fffaafffe2bfffffff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffef,
    0x2a998333eba6755455459599999f3555aab5562aaaaaaaf2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5,
    0x40100000400000004000000000000000401000004⟩

private theorem openWide21 : link openWideAt20 openWideAt21 (Turn.nextBits >>> 2560) 128=true := by
  decide +kernel

private def openWideAt22 : View := ⟨526,
    0x3f7ff557f7c57c77fcff454e7ff7f2afbcf777777affe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2,
    0x2f35755552c5343554b545465af352aa94b333332aaaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552,
    0x10200000000000001020000000000000102000000⟩

private theorem openWide22 : link openWideAt21 openWideAt22 (Turn.nextBits >>> 2688) 128=true := by
  decide +kernel

private def openWideAt23 : View := ⟨545,
    0x1f3febbfe97eeff74f4f4f45f9f7f5eef7ff7ff7e3f5c7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7b,
    0x152aea95695666b5454545456952d56675ab2d72a2d4c5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc59,
    0x1010200000000000001000000000000000000000000⟩

private theorem openWide23 : link openWideAt22 openWideAt23 (Turn.nextBits >>> 2816) 128=true := by
  decide +kernel

private def openWideAt24 : View := ⟨567,
    0x17ffffdddd7efff1ebffbfeabbff5f9f97e9eb97ff95ffcfffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdf,
    0x15aaaacccd56b550aaebaaeaa9554e9695a8aa955e94facaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5,
    0x440100010000000144000000000000004400000000⟩

private theorem openWide24 : link openWideAt23 openWideAt24 (Turn.nextBits >>> 2944) 128=true := by
  decide +kernel

private def openWideAt25 : View := ⟨585,
    0x1551cfc1cf53abf2ffa7abb9deff7ffbfbfafffffffdfff74aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2,
    0x1550cb40c551aad2aaa2a998ceaf56bababab555eaacb5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2,
    0x2010600004100000201000000000000020106000041⟩

private theorem openWide25 : link openWideAt24 openWideAt25 (Turn.nextBits >>> 3072) 128=true := by
  decide +kernel

private def openWideAt26 : View := ⟨607,
    0x4efbffcfcf3beefff5ffc39d39ddd5d7efff9cfbff9fffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffe,
    0x4a69554b4b19a67554eac19518ccd555e6b58cbabe8b55e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e,
    0x1400100014000000140000000000000000000000140⟩

private theorem openWide26 : link openWideAt25 openWideAt26 (Turn.nextBits >>> 3200) 128=true := by
  decide +kernel

private def openWideAt27 : View := ⟨626,
    0x3bfa7a7955fafe3bbf7bffff4fd39d5dfef7fbffef9fe8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177,
    0x296a2a29555aaa19953955554b51954d5a735955e695a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152,
    0x420000010200000042000001020000004200000102⟩

private theorem openWide27 : link openWideAt26 openWideAt27 (Turn.nextBits >>> 3328) 128=true := by
  decide +kernel

private theorem openWide28 : finalCheck openWideAt27 (train pulse wide 30) (Turn.nextBits >>> 3456) 37=true := by
  decide +kernel

private theorem wideCheck : Checked (image long) (train pulse wide 30) Turn.nextBits 3493 :=
  (Bundle.glue openWide1
    (Bundle.glue openWide2
    (Bundle.glue openWide3
    (Bundle.glue openWide4
    (Bundle.glue openWide5
    (Bundle.glue openWide6
    (Bundle.glue openWide7
    (Bundle.glue openWide8
    (Bundle.glue openWide9
    (Bundle.glue openWide10
    (Bundle.glue openWide11
    (Bundle.glue openWide12
    (Bundle.glue openWide13
    (Bundle.glue openWide14
    (Bundle.glue openWide15
    (Bundle.glue openWide16
    (Bundle.glue openWide17
    (Bundle.glue openWide18
    (Bundle.glue openWide19
    (Bundle.glue openWide20
    (Bundle.glue openWide21
    (Bundle.glue openWide22
    (Bundle.glue openWide23
    (Bundle.glue openWide24
    (Bundle.glue openWide25
    (Bundle.glue openWide26
    (Bundle.glue openWide27
    (endBlock openWide28))))))))))))))))))))))))))))

variable {x : Tape} {n j : Nat}

theorem widened (h : At x n (train pulse long j)) (w : Window x n 3493 Turn.after) :
    At x (n+3493) (train pulse wide (j+30)) := certifiedTrain same wideCheck h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
