import Rule30.BobbinRelayRailTwinStageTurnGatedBundleBlocks
import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleScale

/-!
One extra return record extends the rear marker to sixty-five trits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

def mid := digits "22210221020200021212121221022212120222121202221212022212121210212"
private def riseAt1 : View := ⟨40,
    0xff0f5f9eaf,
    0x55054e8aa7,
    0x5450545054500000545054505450000054505450545⟩

private theorem rise1 : link (image endMark) riseAt1 Turn.nextBits 128=true := by
  decide +kernel

private def riseAt2 : View := ⟨57,
    0xfee9eaeefff3dd,
    0xaa68aa667552cc,
    0x5040100000400000504000000000000000400000004⟩

private theorem rise2 : link riseAt1 riseAt2 (Turn.nextBits >>> 128) 128=true := by
  decide +kernel

private def riseAt3 : View := ⟨75,
    0x7dd77bf3dd77e2efc5d,
    0x34d33ad14d52a2a5454,
    0x1400000014400000140000000000000000000000144⟩

private theorem rise3 : link riseAt2 riseAt3 (Turn.nextBits >>> 256) 128=true := by
  decide +kernel

private def riseAt4 : View := ⟨94,
    0x3fbdfdefdf9fbf3f7e7efcfd,
    0x2b9cf4eb4a96952d2a5a54b4,
    0x3010200030000000301000000000000000100000200⟩

private theorem rise4 : link riseAt3 riseAt4 (Turn.nextBits >>> 384) 128=true := by
  decide +kernel

private def riseAt5 : View := ⟨110,
    0x3ddf77715ff3bfe77fceff9dff3b,
    0x3d4d33314eb19d633ac6758ceb19,
    0x4020400024000000440000000000000004204000200⟩

private theorem rise5 : link riseAt4 riseAt5 (Turn.nextBits >>> 512) 128=true := by
  decide +kernel

private def riseAt6 : View := ⟨131,
    0x7bafcaff553aaa7554eaa9d553aaa7554,
    0x29ab4a75551aaa35546aa8d551aaa3554,
    0x10000004100000041000000000000000100000041⟩

private theorem rise6 : link riseAt5 riseAt6 (Turn.nextBits >>> 640) 128=true := by
  decide +kernel

private def riseAt7 : View := ⟨150,
    0x37fbbbfe2b9cfd39fa73f4e7e9cfd39fa73f4e,
    0x355999d62994b5296a52d4a5a94b5296a52d4a,
    0x200020000000040000000000000004000000200⟩

private theorem rise7 : link riseAt6 riseAt7 (Turn.nextBits >>> 768) 128=true := by
  decide +kernel

private def riseAt8 : View := ⟨169,
    0x1c73ca950fe7fa2efc5df8bbf177e2efc5df8bbf177,
    0xc314a9505656a2a5454a8a95152a2a5454a8a95152,
    0x410000000000000100000000000000000100000000⟩

private theorem rise8 : link riseAt7 riseAt8 (Turn.nextBits >>> 896) 128=true := by
  decide +kernel

private def riseAt9 : View := ⟨191,
    0x15dffaaabf7bffffff7ffefffdfffbfff7ffefffdfffbfff,
    0x14caaaaaaf395556af2d5e5abcb5796af2d5e5abcb5796af,
    0x10000000140000000000000004000000000⟩

private theorem rise9 : link riseAt8 riseAt9 (Turn.nextBits >>> 1024) 128=true := by
  decide +kernel

private def riseAt10 : View := ⟨211,
    0x777773d17fddcf3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cf,
    0x333331515accc52d0a5a14b4296852d0a5a14b4296852d0a5a14b,
    0x1040000010400000104000000000000000400000104⟩

private theorem rise10 : link riseAt9 riseAt10 (Turn.nextBits >>> 1152) 128=true := by
  decide +kernel

private def riseAt11 : View := ⟨227,
    0x55fffd3bbbf5dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15,
    0x555555299954cc29985330a6614cc29985330a6614cc29985330a6614,
    0x410400004100000041000000000000004104000041⟩

private theorem rise11 : link riseAt10 riseAt11 (Turn.nextBits >>> 1280) 128=true := by
  decide +kernel

private def riseAt12 : View := ⟨247,
    0x7fbf4e757defbdcfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfe,
    0x2a9546555d669ccaea95d52baa5754aea95d52baa5754aea95d52baa5754ae,
    0x1450100014500000145000000000000014501000145⟩

private theorem rise12 : link riseAt11 riseAt12 (Turn.nextBits >>> 1408) 128=true := by
  decide +kernel

private def riseAt13 : View := ⟨263,
    0x72afdf3d79ddfebd3fbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbff,
    0x52abcd2d58cd6a9d1596ab2d565aacb5596ab2d565aacb5596ab2d565aacb5596a,
    0x30000000300000003000000030000000300000003⟩

private theorem rise13 : link riseAt12 riseAt13 (Turn.nextBits >>> 1536) 128=true := by
  decide +kernel

private def riseAt14 : View := ⟨282,
    0x1dd77e3a5fcfcfcfefcfdf9fbf3f7e7efcfdf9fbf3f7e7efcfdf9fbf3f7e7efcfdf9fbf,
    0xcd3561a574b4b4aeac5d58bab17562eac5d58bab17562eac5d58bab17562eac5d58bab,
    0x5000400010000000500000000000000000004000100⟩

private theorem rise14 : link riseAt13 riseAt14 (Turn.nextBits >>> 1664) 128=true := by
  decide +kernel

private def riseAt15 : View := ⟨298,
    0xfcfd547957715c57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc,
    0xb4b5542953314c5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac,
    0x1400000000000000140000000000000000000000000⟩

private theorem rise15 : link riseAt14 riseAt15 (Turn.nextBits >>> 1792) 128=true := by
  decide +kernel

private def riseAt16 : View := ⟨314,
    0x2febff3df0febbbfd0faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50f,
    0x2aa9d514d056a9ab50baa17542ea85d50baa17542ea85d50baa17542ea85d50baa17542ea85d50b,
    0x1410400004100000141000000000000014104000041⟩

private theorem rise16 : link riseAt15 riseAt16 (Turn.nextBits >>> 1920) 128=true := by
  decide +kernel

private def riseAt17 : View := ⟨332,
    0xfd7af77ffe3a7fbbffff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ff,
    0x555a732aaa1a5699abd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757a,
    0x4000000001000000000000000100000040⟩

private theorem rise17 : link riseAt16 riseAt17 (Turn.nextBits >>> 2048) 128=true := by
  decide +kernel

private def riseAt18 : View := ⟨350,
    0x3faefd5efe39fe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ff,
    0x2ba655565a195a2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516aa2d545aa8b5516a,
    0x7410700034100000741070003410000074107000341⟩

private theorem rise18 : link riseAt17 riseAt18 (Turn.nextBits >>> 2176) 128=true := by
  decide +kernel

private def riseAt19 : View := ⟨369,
    0x15de79ffd57777ebb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb85770aee15dc2bb8,
    0x154a296ad53332a9985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc29985330a6614cc2998,
    0x7400700034000000740000000000000074007000340⟩

private theorem rise19 : link riseAt18 riseAt19 (Turn.nextBits >>> 2304) 128=true := by
  decide +kernel

private def riseAt20 : View := ⟨387,
    0x2a7a7bf1ceafbdf7b9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3fbe7f7cfef9fdf3,
    0x2a5a5950caabacd3995d52baa5754aea95d52baa5754aea95d52baa5754aea95d52baa5754aea95d52baa5754aea95d52,
    0x40100000000000004000000000000000401000000⟩

private theorem rise20 : link riseAt19 riseAt20 (Turn.nextBits >>> 2432) 128=true := by
  decide +kernel

private def riseAt21 : View := ⟨407,
    0x3bf7fffaafffe2bfffffff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffef,
    0x19f3555aab5562aaaaaaaf2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5,
    0x1410400010100000141000000000000004104000101⟩

private theorem rise21 : link riseAt20 riseAt21 (Turn.nextBits >>> 2560) 128=true := by
  decide +kernel

private def riseAt22 : View := ⟨425,
    0x1f7f2afbcf777777affe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2,
    0xf352aa94b333332aaaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552,
    0x400000010400000140000000000000000400000004⟩

private theorem rise22 : link riseAt21 riseAt22 (Turn.nextBits >>> 2688) 128=true := by
  decide +kernel

private def riseAt23 : View := ⟨445,
    0x1f7f5eef7ff7ff7e3f5c7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7b,
    0x152d56675ab2d72a2d4c5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc59,
    0x3430200034200000343020003420000034302000342⟩

private theorem rise23 : link riseAt22 riseAt23 (Turn.nextBits >>> 2816) 128=true := by
  decide +kernel

private def riseAt24 : View := ⟨462,
    0x3f5f9f97e9eb97ff95ffcfffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdf,
    0x154e9695a8aa955e94facaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757aeaf5d5,
    0x400100000000000040000000000000004001000000⟩

private theorem rise24 : link riseAt23 riseAt24 (Turn.nextBits >>> 2944) 128=true := by
  decide +kernel

private def riseAt25 : View := ⟨482,
    0x3f7ffbfbfafffffffdfff74aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2aba5574aae955d2,
    0x2f56bababab555eaacb5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2a9a5534aa6954d2,
    0x2010200030100000201020003010000020102000301⟩

private theorem rise25 : link riseAt24 riseAt25 (Turn.nextBits >>> 3072) 128=true := by
  decide +kernel

private def riseAt26 : View := ⟨501,
    0x1dd5d7efff9cfbff9fffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffe,
    0xcd555e6b58cbabe8b55e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e5abcb5796af2d5e,
    0x1450100014500000145000000000000004501000145⟩

private theorem rise26 : link riseAt25 riseAt26 (Turn.nextBits >>> 3200) 128=true := by
  decide +kernel

private def riseAt27 : View := ⟨511,
    0x55dfef7fbffef9fe8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177e2efc5df8bbf177,
    0x54d5a735955e695a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152a2a5454a8a95152,
    0x30000000000000000000000000000000200⟩

private theorem rise27 : link riseAt26 riseAt27 (Turn.nextBits >>> 3328) 128=true := by
  decide +kernel

private theorem rise28 : finalCheck riseAt27 (train pulse mid 30) (Turn.nextBits >>> 3456) 37=true := by
  decide +kernel

private theorem zeroTest : Checked (image endMark) (train pulse mid 30) Turn.nextBits 3493 :=
  (Bundle.glue rise1
    (Bundle.glue rise2
    (Bundle.glue rise3
    (Bundle.glue rise4
    (Bundle.glue rise5
    (Bundle.glue rise6
    (Bundle.glue rise7
    (Bundle.glue rise8
    (Bundle.glue rise9
    (Bundle.glue rise10
    (Bundle.glue rise11
    (Bundle.glue rise12
    (Bundle.glue rise13
    (Bundle.glue rise14
    (Bundle.glue rise15
    (Bundle.glue rise16
    (Bundle.glue rise17
    (Bundle.glue rise18
    (Bundle.glue rise19
    (Bundle.glue rise20
    (Bundle.glue rise21
    (Bundle.glue rise22
    (Bundle.glue rise23
    (Bundle.glue rise24
    (Bundle.glue rise25
    (Bundle.glue rise26
    (Bundle.glue rise27
    (endBlock rise28))))))))))))))))))))))))))))

private theorem across {w : Nat} {s : Route} {u a v b : Trace}
    (h : accepts v b s w u a=true) : walk u w.testBit (Twin.length s)=v := by
  have split (t : Trace) (w i j : Nat) :
      walk t w.testBit (i+j)=walk (walk t w.testBit i) (w >>> i).testBit j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [←Nat.add_assoc,walk,ih,walk,Nat.testBit_shiftRight]
  induction s generalizing u a w with
  | nil =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1
  | cons z s ih =>
    rw [accepts,Bool.and_eq_true] at h
    have e := h.1
    simp only [Link.valid,Bool.and_eq_true,beq_iff_eq] at e
    rw [Twin.length,split,e.1.1]
    exact ih h.2

private theorem stabilizes {w l : Nat} {s : Route} {u a v b : Trace}
    (h : accepts v b s w u a=true)
    (e : Twin.length s=l)
    (t : Repeat.manyBits u w % 2^l=w % 2^l) : Steady u v w l := by
  apply steady _ t
  rw [←e]
  exact across h

theorem same : Steady pulse pulse Turn.nextBits 3493 :=
  stabilizes Turn.Rear.checked rfl (by decide +kernel)

variable {x : Tape} {n j : Nat}

theorem primed (h : At x n (train pulse endMark j)) (w : Window x n 3493 Turn.after) :
    At x (n+3493) (train pulse mid (j+30)) := certifiedTrain same zeroTest h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
