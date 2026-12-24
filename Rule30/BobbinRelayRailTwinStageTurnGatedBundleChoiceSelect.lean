import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoice
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStream

/-!
Kernel checks of a long continuation of the retained selector. Both
branches retain at least six full periods of known trits past the count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

def tail (b : Bool) : Trace :=
  if b then digits "22210221020200021222120222121212102210221021202221210021212121212121210212020021221202020221"
  else digits "2221022102020021221022100020212121212121212121221212122121202021210020222120221022100021212120222120021221200"

private def lowerAt1 : View := ⟨38,
    0x155ebf9eaf,
    0x15569e8aa7,
    0x5450500014500000545000000000000004505000145⟩

private theorem lower1 : link (image (Flip.mark false)) lowerAt1 Twin.selectorBits 128=true := by
  decide +kernel

private def lowerAt2 : View := ⟨61,
    0x1ffaaabebebef9fb,
    0xaaaaaaaae9e68ba,
    0x1400100000000000140000000000000004000000000⟩

private theorem lower2 : link lowerAt1 lowerAt2 (Twin.selectorBits >>> 128) 128=true := by
  decide +kernel

private def lowerAt3 : View := ⟨84,
    0xe7e7df9fffe55f3fbe7f7,
    0xa5a2ca9555a54d2f9a5f3,
    0x400000010000000040000001000000004000000100⟩

private theorem lower3 : link lowerAt2 lowerAt3 (Twin.selectorBits >>> 256) 128=true := by
  decide +kernel

private def lowerAt4 : View := ⟨104,
    0xbbff9de7ddfdfa73ebbfd77fae,
    0x9ad594a2ccad6a52ea95d52baa,
    0x100014000000000000000000000000000000140⟩

private theorem lower4 : link lowerAt3 lowerAt4 (Twin.selectorBits >>> 384) 128=true := by
  decide +kernel

private def lowerAt5 : View := ⟨119,
    0x4f7e7c5dffba557fefffdfffbfff7f,
    0x4b5a2c54aa9a553aeaf5d5ebabd757,
    0x200024000000040000000000000000000000240⟩

private theorem lower5 : link lowerAt4 lowerAt5 (Twin.selectorBits >>> 512) 128=true := by
  decide +kernel

private def lowerAt6 : View := ⟨134,
    0x3e7e7bfeb95557cfc79f8f3f1e7e3cfc79,
    0x1a5a596aa955534b4296852d0a5a14b429,
    0x1000000000400000100000000000000000400000004⟩

private theorem lower6 : link lowerAt5 lowerAt6 (Twin.selectorBits >>> 640) 128=true := by
  decide +kernel

private def lowerAt7 : View := ⟨157,
    0xabfbfbff5dfefe9cfaeff5dfebbfd77faeff5df,
    0xaababab54caa5a94baa5754aea95d52baa5754a,
    0x5050500010500000505000000000000000505000105⟩

private theorem lower7 : link lowerAt6 lowerAt7 (Twin.selectorBits >>> 768) 128=true := by
  decide +kernel

private def lowerAt8 : View := ⟨176,
    0xff95ee7efff9ebbff9dff97ff2ffe5ffcbff97ff2ffe,
    0xaa94e62ead6969ab594ea95552aaa5554aaa95552aaa,
    0x6400700014000000640070001400000064007000140⟩

private theorem lower8 : link lowerAt7 lowerAt8 (Twin.selectorBits >>> 896) 128=true := by
  decide +kernel

private def lowerAt9 : View := ⟨192,
    0xa2ff8fddfddffd2aef77f3ee3ddc7bb8f771eee3ddc7bb8f,
    0xa2b58b4d5d4d552aa532b1662ccc5998b3316662ccc5998b,
    0x200030000000200000000000000000002000300⟩

private theorem lower9 : link lowerAt8 lowerAt9 (Twin.selectorBits >>> 1024) 128=true := by
  decide +kernel

private def lowerAt10 : View := ⟨210,
    0x3f754f75f97ffba7f75dfbf5faabf557eaafd55faabf557eaafd5,
    0x15354535695559a57554a9556aaad555aaab5556aaad555aaab55,
    0x1440100004400000144000000000000014401000044⟩

private theorem lower10 : link lowerAt9 lowerAt10 (Twin.selectorBits >>> 1152) 128=true := by
  decide +kernel

private def lowerAt11 : View := ⟨229,
    0x154f3bfcaa755caaa3cff3f4e7e9cfd39fa73f4e7e9cfd39fa73f4e7e9,
    0x154b1ab4aa3554aaa14b52d4a5a94b5296a52d4a5a94b5296a52d4a5a9,
    0x3400700034000000340000000000000034007000340⟩

private theorem lower11 : link lowerAt10 lowerAt11 (Twin.selectorBits >>> 1280) 128=true := by
  decide +kernel

private def lowerAt12 : View := ⟨250,
    0x3ffaeb9d17f3faa9f7f3f15c57f8aff15fe2bfc57f8aff15fe2bfc57f8aff1,
    0x156a6a951552aaa975d2b14c5358a6b14d629ac5358a6b14d629ac5358a6b1,
    0x10500010100000001000000000000000104000001⟩

private theorem lower12 : link lowerAt11 lowerAt12 (Twin.selectorBits >>> 1408) 128=true := by
  decide +kernel

private def lowerAt13 : View := ⟨270,
    0x27ffc7e97e39d3d5557fbbdfbbfd0faa1f543ea87d50faa1f543ea87d50faa1f543e,
    0x25ab45a956195155555599d69ab50baa17542ea85d50baa17542ea85d50baa17542e,
    0x2000300010000000200000000000000000002000100⟩

private theorem lower13 : link lowerAt12 lowerAt13 (Twin.selectorBits >>> 1536) 128=true := by
  decide +kernel

private theorem lower14 : finalCheck lowerAt13 (train pulse (tail false) 11) (Twin.selectorBits >>> 1664) 23=true := by
  decide +kernel

private theorem lowerGood : Checked (image (Flip.mark false)) (train pulse (tail false) 11) Twin.selectorBits 1687 :=
  (Bundle.glue lower1
    (Bundle.glue lower2
    (Bundle.glue lower3
    (Bundle.glue lower4
    (Bundle.glue lower5
    (Bundle.glue lower6
    (Bundle.glue lower7
    (Bundle.glue lower8
    (Bundle.glue lower9
    (Bundle.glue lower10
    (Bundle.glue lower11
    (Bundle.glue lower12
    (Bundle.glue lower13
    (endBlock lower14))))))))))))))

private def upperAt1 : View := ⟨30,
    0xf5f9eaf,
    0x54e8aa7,
    0x450000000100000045000000000000000500000001⟩

private theorem upper1 : link (image (Flip.mark true)) upperAt1 Twin.selectorBits 128=true := by
  decide +kernel

private def upperAt2 : View := ⟨56,
    0xafdf3ffabef9fb,
    0xabcd2d6a9e68ba,
    0x3000300030000000300000000000000000002000300⟩

private theorem upper2 : link upperAt1 upperAt2 (Twin.selectorBits >>> 128) 128=true := by
  decide +kernel

private def upperAt3 : View := ⟨74,
    0x3fdeaabff15f3fbe7f7,
    0x2acaaaaeb14d2f9a5f3,
    0x2000200000000000240000000000000004000000000⟩

private theorem upper3 : link upperAt2 upperAt3 (Twin.selectorBits >>> 256) 128=true := by
  decide +kernel

private def upperAt4 : View := ⟨91,
    0x3f4f577fbfa73ebbfd77fae,
    0x1745552a96a52ea95d52baa,
    0x500010000000100000000000000000004000000⟩

private theorem upper4 : link upperAt3 upperAt4 (Twin.selectorBits >>> 384) 128=true := by
  decide +kernel

private def upperAt5 : View := ⟨115,
    0x73f3ef5fc7e557fefffdfffbfff7f,
    0x52d1655745a553aeaf5d5ebabd757,
    0x420000004200000042000000000000004200000042⟩

private theorem upper5 : link upperAt4 upperAt5 (Twin.selectorBits >>> 512) 128=true := by
  decide +kernel

private def upperAt6 : View := ⟨130,
    0x1f8f7e9eb9fcfcfc79f8f3f1e7e3cfc79,
    0x158b2a8aa974b4b4296852d0a5a14b429,
    0x4040100000000000500000000000000000400000000⟩

private theorem upper6 : link upperAt5 upperAt6 (Twin.selectorBits >>> 640) 128=true := by
  decide +kernel

private def upperAt7 : View := ⟨152,
    0x9efffba7aa87d77faeff5dfebbfd77faeff5df,
    0x965aa9a2aa85d52baa5754aea95d52baa5754a,
    0x2000000004000000240000000000000004000000000⟩

private theorem upper7 : link upperAt6 upperAt7 (Twin.selectorBits >>> 768) 128=true := by
  decide +kernel

private def upperAt8 : View := ⟨173,
    0x1fddfeb9feabfceffcbff97ff2ffe5ffcbff97ff2ffe,
    0x1accd6a96aaaaca754aaa95552aaa5554aaa95552aaa,
    0x200004000000000000000000000000000000200⟩

private theorem upper8 : link upperAt7 upperAt8 (Twin.selectorBits >>> 896) 128=true := by
  decide +kernel

private def upperAt9 : View := ⟨190,
    0x37dd3ff5ff14fffbf9f71eee3ddc7bb8f771eee3ddc7bb8f,
    0x334d2b54eb14ad5958b316662ccc5998b3316662ccc5998b,
    0x4020600000200000402000000000000000206000002⟩

private theorem upper9 : link upperAt8 upperAt9 (Twin.selectorBits >>> 1024) 128=true := by
  decide +kernel

private def upperAt10 : View := ⟨210,
    0x3bbbcbfff15de2aefdfafd55faabf557eaafd55faabf557eaafd5,
    0x19994aaab14ca2a654aab5556aaad555aaab5556aaad555aaab55,
    0x1410000014100000141000000000000004100000041⟩

private theorem upper10 : link upperAt9 upperAt10 (Twin.selectorBits >>> 1152) 128=true := by
  decide +kernel

private def upperAt11 : View := ⟨230,
    0x3beaafff9efd7e7bf9fa73f4e7e9cfd39fa73f4e7e9cfd39fa73f4e7e9,
    0x19aaaad696555a59a96a52d4a5a94b5296a52d4a5a94b5296a52d4a5a9,
    0x410000004000000041000000000000000100000040⟩

private theorem upper11 : link upperAt10 upperAt11 (Twin.selectorBits >>> 1280) 128=true := by
  decide +kernel

private def upperAt12 : View := ⟨249,
    0x1dffbfa77aabfffd5f8ae2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff1,
    0x14ababa52aa9d6b5558a629ac5358a6b14d629ac5358a6b14d629ac5358a6b1,
    0x400000014000000040000001400000004000000140⟩

private theorem upper12 : link upperAt11 upperAt12 (Twin.selectorBits >>> 1408) 128=true := by
  decide +kernel

private def upperAt13 : View := ⟨269,
    0xe7eefff3dd50fdddff5ddfe87d50faa1f543ea87d50faa1f543ea87d50faa1f543e,
    0x65a67d514d50b4ccab54d5a85d50baa17542ea85d50baa17542ea85d50baa17542e,
    0x5050500010100000505000000000000000504000101⟩

private theorem upper13 : link upperAt12 upperAt13 (Twin.selectorBits >>> 1536) 128=true := by
  decide +kernel

private theorem upper14 : finalCheck upperAt13 (train pulse (tail true) 12) (Twin.selectorBits >>> 1664) 23=true := by
  decide +kernel

private theorem upperGood : Checked (image (Flip.mark true)) (train pulse (tail true) 12) Twin.selectorBits 1687 :=
  (Bundle.glue upper1
    (Bundle.glue upper2
    (Bundle.glue upper3
    (Bundle.glue upper4
    (Bundle.glue upper5
    (Bundle.glue upper6
    (Bundle.glue upper7
    (Bundle.glue upper8
    (Bundle.glue upper9
    (Bundle.glue upper10
    (Bundle.glue upper11
    (Bundle.glue upper12
    (Bundle.glue upper13
    (endBlock upper14))))))))))))))

variable {x : Tape} {n i : Nat} {b : Bool}

theorem bitTrain (b : Bool) (i : Nat) : train pulse (Flip.mark b) i=Flip.line b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [train,Flip.line,ih]

theorem extendedTail (h : At x n (Flip.line b i)) (w : Window x n 1687 Twin.selector) :
    At x (n+1687) (train pulse (tail b) (i+(11+b.toNat))) := by
  rw [←bitTrain] at h
  apply certifiedTrain Stream.stable _ h w
  cases b
  · exact lowerGood
  exact upperGood

theorem trimTail (g : At x n (train pulse (tail b) i)) : At x n (Flip.line b i) := by
  induction i generalizing x with
  | zero =>
    rw [train] at g
    have t : tail b=Flip.mark b++(tail b).drop 15 := by cases b <;> rfl
    rw [t] at g
    exact (At.take g).1
  | succ i ih =>
    obtain ⟨a,r⟩ := At.take (a:=pulse) (b:=train pulse (tail b) i) g
    exact a.extend (ih r)

theorem chosen (h : At x n (Flip.line b i)) (w : Window x n 1687 Twin.selector) :
    At x (n+1687) (Flip.line b (i+11+b.toNat)) := by
  rw [Nat.add_assoc]
  exact trimTail (extendedTail h w)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
