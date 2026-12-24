import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWideCommon
import Rule30.BobbinRelayRailFifteenBranchPickFlip

/-!
A 635-ray adapter writes the original rear zero bit into the retained
Flip marker. Both counts and the post-subtraction XOR are on one orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

def bits : Nat := 0x6161aed09ada5807789eaecf24d845c7830a2f2234dfd2c51a6fe96586407ab87ca03d5b679407aea6f0614971a81bfa588d3532899f293d40c45f0a8b8ff94ed2c469b68f76797bb7dc3bf854971df
def extra (b : Bool) := if b then 5 else 6
def layout (s : Tape) := Reread.wire false (Rec.concat bits.testBit 635 s)

private def path : Forward.Track := [
  ⟨1,2,digits "021221200212002",digits "202120202"⟩,
  ⟨7,5,digits "212020212121210",digits "02021212202"⟩,
  ⟨5,8,digits "212121210212020",digits "1212000"⟩,
  ⟨5,6,digits "210212020212121",digits "20202"⟩,
  ⟨5,4,digits "020212121210212",digits "0200212"⟩,
  ⟨1,2,digits "021221200212002",digits "202002"⟩,
  ⟨7,8,digits "212020212121210",digits "002122"⟩,
  ⟨1,3,digits "002021221200212",digits "0202"⟩,
  ⟨25,20,digits "120202121212102",digits "00202"⟩,
  ⟨5,3,digits "121212102120202",digits "120200"⟩,
  ⟨1,3,digits "212002120020212",digits "01212"⟩,
  ⟨25,19,digits "212121021202021",digits "12202"⟩,
  ⟨1,3,digits "120021200202122",digits "20212"⟩,
  ⟨7,6,digits "021212121021202",digits "02120"⟩,
  ⟨1,2,digits "122120021200202",digits "21222"⟩,
  ⟨25,17,digits "212121210212020",digits "1220202"⟩,
  ⟨1,3,digits "221200212002021",digits "2021212"⟩,
  ⟨7,6,digits "020212121210212",digits "0212002"⟩,
  ⟨1,2,digits "021221200212002",digits "2122220"⟩,
  ⟨25,17,digits "202121212102120",digits "122020212"⟩,
  ⟨1,3,digits "212212002120020",digits "202121212"⟩,
  ⟨7,6,digits "120202121212102",digits "0212002122"⟩,
  ⟨1,2,digits "020212212002120",digits "2122220122"⟩,
  ⟨25,17,digits "202021212121021",digits "1220202122"⟩,
  ⟨5,6,digits "212121021202021",digits "2121221212"⟩,
  ⟨1,1,digits "120021200202122",digits "02020212212"⟩,
  ⟨7,6,digits "021212121021202",digits "12121200012"⟩,
  ⟨5,5,digits "121021202021212",digits "121200212212"⟩,
  ⟨1,3,digits "021200202122120",digits "02120202122"⟩,
  ⟨25,19,digits "210212020212121",digits "2220212020"⟩,
  ⟨1,1,digits "212002021221200",digits "02020021212"⟩,
  ⟨7,6,digits "121210212020212",digits "1212120202"⟩,
  ⟨1,1,digits "200212002021221",digits "12212001212"⟩,
  ⟨25,20,digits "212102120202121",digits "1222021212"⟩,
  ⟨5,6,digits "120202121212102",digits "2212001212"⟩,
  ⟨5,6,digits "121212102120202",digits "22121212"⟩,
  ⟨5,6,digits "102120202121212",digits "2220122"⟩,
  ⟨5,6,digits "202121212102120",digits "212002"⟩,
  ⟨5,4,digits "212102120202121",digits "02000202"⟩,
  ⟨5,5,digits "120202121212102",digits "012121212"⟩,
  ⟨1,2,digits "020212212002120",digits "202020202"⟩,
  ⟨7,5,digits "102120202121212",digits "0202122120"⟩,
  ⟨5,8,digits "202121212102120",digits "12121212"⟩,
  ⟨5,6,digits "212102120202121",digits "2020212"⟩,
  ⟨1,2,digits "002120020212212",digits "1222012"⟩,
  ⟨25,20,digits "121021202021212",digits "1220202"⟩,
  ⟨1,3,digits "021200202122120",digits "2021212"⟩,
  ⟨7,6,digits "212121021202021",digits "0212002"⟩,
  ⟨5,3,digits "021202021212121",digits "121212120"⟩,
  ⟨5,6,digits "021212121021202",digits "2020212"⟩,
  ⟨5,4,digits "121021202021212",digits "02002122"⟩,
  ⟨1,2,digits "021200202122120",digits "20200202"⟩,
  ⟨7,8,digits "212121021202021",digits "00212212"⟩,
  ⟨1,3,digits "120021200202122",digits "0202122"⟩,
  ⟨25,20,digits "121210212020212",digits "0020200"⟩,
  ⟨1,2,digits "200212002021221",digits "2001212"⟩,
  ⟨7,5,digits "212121210212020",digits "020201220"⟩,
  ⟨1,2,digits "221200212002021",digits "2021201212"⟩,
  ⟨25,19,digits "121212102120202",digits "012201212"⟩,
  ⟨1,2,digits "212002120020212",digits "20212002"⟩,
  ⟨7,5,digits "202121212102120",digits "02021200212"⟩,
  ⟨1,2,digits "212212002120020",digits "20212222012"⟩,
  ⟨25,19,digits "021212121021202",digits "012200212212"⟩,
  ⟨1,2,digits "122120021200202",digits "202120202122"⟩,
  ⟨7,5,digits "202021212121021",digits "020212122020"⟩,
  ⟨1,2,digits "202122120021200",digits "202122121222"⟩,
  ⟨25,19,digits "020212121210212",digits "012201212"⟩]

private theorem front :
    Forward.inspect pulse (lead true) path bits 0 pulse (lead false)=true := by
  decide +kernel

theorem stable : Steady pulse pulse bits 635 := by
  apply steady <;> decide +kernel

private def absentAt1 : View := ⟨131,
    0x73f7fdf7ff9ffffdff1dfe2a7af4f5e9e,
    0x32d2acd2d696b55cb50cd62a2a7454e8a,
    0x410000000100000041000000000000000100000001⟩

private theorem absent1 : link (image (residual false false)) absentAt1 bits 128=true := by
  decide +kernel

private def absentAt2 : View := ⟨151,
    0x73fcfaafcf3ffaa9ef4f4f74abff7ffefffdff,
    0x52d4baa74b156aa8a7454b34a9d757aeaf5d5e,
    0x6420600024200000642000000000000004206000242⟩

private theorem absent2 : link absentAt1 absentAt2 (bits >>> 128) 128=true := by
  decide +kernel

private def absentAt3 : View := ⟨168,
    0xdffffdcffeeef5771cf5fffdeaaefffdfffbfff7ff,
    0xd55d5ccad66655330c54eaacaaa65abcb5796af2d5,
    0x42000000000000000000000000⟩

private theorem absent3 : link absentAt2 absentAt3 (bits >>> 256) 128=true := by
  decide +kernel

private def absentAt4 : View := ⟨188,
    0x77fd7fff7e1f9ebbdd3d3d3a7b9cfd39fa73f4e7e9cfd39,
    0x52ad5aab5a0a96a94d15152a5994b5296a52d4a5a94b529,
    0x4040500010400000504000000000000000404000004⟩

private theorem absent4 : link absentAt3 absentAt4 (bits >>> 384) 128=true := by
  decide +kernel

private theorem absent5 : finalCheck absentAt4 (train pulse (Flip.mark true) 6) (bits >>> 512) 123=true := by
  decide +kernel

private theorem absentDone : Checked (image (residual false false)) (train pulse (Flip.mark true) 6) bits 635 :=
  (Bundle.glue absent1
    (Bundle.glue absent2
    (Bundle.glue absent3
    (Bundle.glue absent4
    (endBlock absent5)))))

private def presentAt1 : View := ⟨76,
    0xfff03d3cb9ffd4f5e9e,
    0xaab01514a96b5454e8a,
    0x6420600064200000642000000000000064206000642⟩

private theorem present1 : link (image (residual true false)) presentAt1 bits 128=true := by
  decide +kernel

private def presentAt2 : View := ⟨93,
    0xf5eeee77ff77957fefffdff,
    0x54e66652af52953aeaf5d5e,
    0x400010000000000000000000000000004000000⟩

private theorem present2 : link presentAt1 presentAt2 (bits >>> 128) 128=true := by
  decide +kernel

private def presentAt3 : View := ⟨107,
    0x755551cfdfdffd55dfffbfff7ff,
    0x355550cbd5d5d554cb5796af2d5,
    0x1410100010500000141000000000000004101000105⟩

private theorem present3 : link presentAt2 presentAt3 (bits >>> 256) 128=true := by
  decide +kernel

private def presentAt4 : View := ⟨126,
    0x3ddff3f5df7fc5739fa73f4e7e9cfd39,
    0x2cd752d4cb3ac53296a52d4a5a94b529,
    0x200000000000001000000000000000102000000⟩

private theorem present4 : link presentAt3 presentAt4 (bits >>> 384) 128=true := by
  decide +kernel

private theorem present5 : finalCheck presentAt4 (train pulse (Flip.mark false) 5) (bits >>> 512) 123=true := by
  decide +kernel

private theorem presentDone : Checked (image (residual true false)) (train pulse (Flip.mark false) 5) bits 635 :=
  (Bundle.glue present1
    (Bundle.glue present2
    (Bundle.glue present3
    (Bundle.glue present4
    (endBlock present5)))))

variable {x s : Tape} {n i j B : Nat} {b a : Bool}

theorem writes (h : At x n (train pulse (residual b false) j)) (w : Window x n 635 bits.testBit) :
    At x (n+635) (train pulse (Flip.mark (!b)) (j+extra b)) := by
  apply certifiedTrain stable _ h w
  cases b
  · exact absentDone
  exact presentDone

theorem transfer (p : Reread.Ready x n (B+i) j a (layout s)) :
    Pair (steps x 28) (n+1950) (lead true) (Flip.mark (j==0))
      (B+91+credit i j) (22+j+3*Rear.cost j) ∧ drop (steps x 28) (n+1950)=s := by
  obtain ⟨u,t⟩ := p.across
  obtain ⟨w,r⟩ := Stage.unpack t
  have g := Turn.advance (g:=30) (by omega) front rfl rfl u.forward w
  have e := writes u.backward w
  rw [show 52+B+credit i j+9+30=B+91+credit i j by omega] at g
  rw [show (!(j != 0))=(j==0) by change (!(!(j==0)))=(j==0);rw [Bool.not_not],
      show j+reserve (j != 0)+3+extra (j != 0)=22+j+3*Rear.cost j by
        cases j <;> simp [extra,reserve,Rear.cost] <;> omega] at e
  exact ⟨⟨g,e⟩,r⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
