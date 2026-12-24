import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWideCommon
import Rule30.BobbinRelayRailTwinFrontSelect

/-!
The standard 1,687-ray selector compensates the two residual offsets.
The rear counter returns exactly, including at zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 280000000

def offset (b : Bool) := if b then 15 else 19
def supply (s : Tape) := Rec.concat Twin.selector 1687 s
def layout (s : Tape) := Reread.wire true (supply s)

private theorem across {w d : Nat} {s : Forward.Track} {u a v b : Trace}
    (h : Forward.inspect v b s w d u a=true) :
    walk u w.testBit (Forward.length s)=v := by
  have split (t : Trace) (w i j : Nat) :
      walk t w.testBit (i+j)=walk (walk t w.testBit i) (w >>> i).testBit j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [←Nat.add_assoc,walk,ih,walk,Nat.testBit_shiftRight]
  induction s generalizing u a w d with
  | nil =>
    simp only [Forward.inspect,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1
  | cons z s ih =>
    rw [Forward.inspect,Bool.and_eq_true] at h
    have e := h.1
    simp only [Twin.Path.good,Bool.and_eq_true,beq_iff_eq] at e
    have m : ∀i<z.span,w.testBit i=(w%2^z.span).testBit i :=
      fun _ l => by simp [Nat.testBit_mod_two_pow,l]
    rw [Forward.length,split,cover m,e.1.1.1.1.2]
    exact ih h.2

private theorem stabilizes {w l d : Nat} {s : Forward.Track} {u a v b : Trace}
    (h : Forward.inspect v b s w d u a=true) (e : Forward.length s=l)
    (t : Repeat.manyBits u w % 2^l=w % 2^l) : Steady u v w l := by
  apply steady _ t
  rw [←e]
  exact across h

theorem stable : Steady pulse pulse Twin.selectorBits 1687 :=
  stabilizes Twin.FrontSelect.checked rfl (by decide +kernel)

def common := digits "2221022102020002122212022212121210221022102120222121002121212121212121"

private def absentAt1 : View := ⟨134,
    0x3f7fffef415f7a573fafdebbfbddf7bbef,
    0x2d3aaaa5414f2a532aab4ea969ccd399a7,
    0x3010200030100000301020003010000030102000301⟩

private theorem absent1 : link (image (residual false true)) absentAt1 Twin.selectorBits 128=true := by
  decide +kernel

private def absentAt2 : View := ⟨149,
    0x1ff5dffffbffbddd3febdfbf3f7e7efcfdf9fb,
    0x15754b5abad5accd156acbab17562eac5d58ba,
    0x400600000000000040000000000000004006000000⟩

private theorem absent2 : link absentAt1 absentAt2 (Twin.selectorBits >>> 128) 128=true := by
  decide +kernel

private def absentAt3 : View := ⟨167,
    0x2bef57777ffa8f4eefdf3fbe7f7cfef9fdf3fbe7f7,
    0x29a553335aaa854667cd2f9a5f34be697cd2f9a5f3,
    0x50000000100000001000000000000000500000001⟩

private theorem absent3 : link absentAt2 absentAt3 (Twin.selectorBits >>> 256) 128=true := by
  decide +kernel

private def absentAt4 : View := ⟨188,
    0xfe3cabf75dffffe2eff5dfebbfd77faeff5dfebbfd77fae,
    0xaa14aaf554b55562a5754aea95d52baa5754aea95d52baa,
    0x3010300030100000301030003010000030103000301⟩

private theorem absent4 : link absentAt3 absentAt4 (Twin.selectorBits >>> 384) 128=true := by
  decide +kernel

private def absentAt5 : View := ⟨204,
    0xeefff7e3d51dfffbfff7ffefffdfffbfff7ffefffdfffbfff7f,
    0xa6aab2a1550d5ebabd757aeaf5d5ebabd757aeaf5d5ebabd757,
    0x200004000000040000000000000004002000040⟩

private theorem absent5 : link absentAt4 absentAt5 (Twin.selectorBits >>> 512) 128=true := by
  decide +kernel

private def absentAt6 : View := ⟨215,
    0x7bbbff9f9f8f3f1e7e3cfc79f8f3f1e7e3cfc79f8f3f1e7e3cfc79,
    0x39a95a9696852d0a5a14b4296852d0a5a14b4296852d0a5a14b429,
    0x1000000010000000140000000000000004000000000⟩

private theorem absent6 : link absentAt5 absentAt6 (Twin.selectorBits >>> 640) 128=true := by
  decide +kernel

private def absentAt7 : View := ⟨234,
    0x39fe9cfaeff5dfebbfd77faeff5dfebbfd77faeff5dfebbfd77faeff5df,
    0x296a94baa5754aea95d52baa5754aea95d52baa5754aea95d52baa5754a,
    0x40000000000000004002000000⟩

private theorem absent7 : link absentAt6 absentAt7 (Twin.selectorBits >>> 768) 128=true := by
  decide +kernel

private def absentAt8 : View := ⟨250,
    0x2aaf7f9dff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe,
    0x2aab5594ea95552aaa5554aaa95552aaa5554aaa95552aaa5554aaa95552aaa,
    0x200000000000000000000000000000002000100⟩

private theorem absent8 : link absentAt7 absentAt8 (Twin.selectorBits >>> 896) 128=true := by
  decide +kernel

private def absentAt9 : View := ⟨273,
    0x1fffe29fff7f3ee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f,
    0xd5d6295ab2b1662ccc5998b3316662ccc5998b3316662ccc5998b3316662ccc5998b,
    0x1000000010400000100000000000000000400000000⟩

private theorem absent9 : link absentAt8 absentAt9 (Twin.selectorBits >>> 1024) 128=true := by
  decide +kernel

private def absentAt10 : View := ⟨292,
    0xffe2bbc55dfbf5faabf557eaafd55faabf557eaafd55faabf557eaafd55faabf557eaafd5,
    0x556299454ca9556aaad555aaab5556aaad555aaab5556aaad555aaab5556aaad555aaab55,
    0x1400000000000000140000000000000014000000000⟩

private theorem absent10 : link absentAt9 absentAt10 (Twin.selectorBits >>> 1152) 128=true := by
  decide +kernel

private def absentAt11 : View := ⟨310,
    0x3f3dfafcf7f3f4e7e9cfd39fa73f4e7e9cfd39fa73f4e7e9cfd39fa73f4e7e9cfd39fa73f4e7e9,
    0x2d2caab4b352d4a5a94b5296a52d4a5a94b5296a52d4a5a94b5296a52d4a5a94b5296a52d4a5a9,
    0x10000000000000201000000000000000100000000⟩

private theorem absent11 : link absentAt10 absentAt11 (Twin.selectorBits >>> 1280) 128=true := by
  decide +kernel

private def absentAt12 : View := ⟨328,
    0xef557fffabf15c57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff1,
    0xa5553ad6aab14c5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac5358a6b1,
    0x410200014100000041020001410000004102000141⟩

private theorem absent12 : link absentAt11 absentAt12 (Twin.selectorBits >>> 1408) 128=true := by
  decide +kernel

private def absentAt13 : View := ⟨352,
    0xfe7baa1fbbbfebbbfd0faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50faa1f543e,
    0xaa29aa1699956a9ab50baa17542ea85d50baa17542ea85d50baa17542ea85d50baa17542ea85d50baa17542e,
    0x6400600000000000640000000000000004006000000⟩

private theorem absent13 : link absentAt12 absentAt13 (Twin.selectorBits >>> 1536) 128=true := by
  decide +kernel

private theorem absent14 : finalCheck absentAt13 (train pulse common (offset false)) (Twin.selectorBits >>> 1664) 23=true := by
  decide +kernel

private theorem absentDone : Checked (image (residual false true)) (train pulse common (offset false)) Twin.selectorBits 1687 :=
  (Bundle.glue absent1
    (Bundle.glue absent2
    (Bundle.glue absent3
    (Bundle.glue absent4
    (Bundle.glue absent5
    (Bundle.glue absent6
    (Bundle.glue absent7
    (Bundle.glue absent8
    (Bundle.glue absent9
    (Bundle.glue absent10
    (Bundle.glue absent11
    (Bundle.glue absent12
    (Bundle.glue absent13
    (endBlock absent14))))))))))))))

private def presentAt1 : View := ⟨75,
    0x7ffdff5eefbddf7bbef,
    0x5554b54e669ccd399a7,
    0x6420600024200000642000000000000004206000242⟩

private theorem present1 : link (image (residual true true)) presentAt1 Twin.selectorBits 128=true := by
  decide +kernel

private def presentAt2 : View := ⟨97,
    0xf7cf4577df3f7e7efcfdf9fb,
    0x53454533cd17562eac5d58ba,
    0x410500010100000041000000000000004104000001⟩

private theorem present2 : link presentAt1 presentAt2 (Twin.selectorBits >>> 128) 128=true := by
  decide +kernel

private def presentAt3 : View := ⟨113,
    0x7feff74abe7f7cfef9fdf3fbe7f7,
    0x5aead34a9a5f34be697cd2f9a5f3,
    0x1400100000100000140000000000000004000000001⟩

private theorem present3 : link presentAt2 presentAt3 (Twin.selectorBits >>> 256) 128=true := by
  decide +kernel

private def presentAt4 : View := ⟨131,
    0x551d2af7f4e7d77faeff5dfebbfd77fae,
    0x550d2ab2d4a5d52baa5754aea95d52baa,
    0x1400100014000000140000000000000014001000140⟩

private theorem present4 : link presentAt3 presentAt4 (Twin.selectorBits >>> 384) 128=true := by
  decide +kernel

private def presentAt5 : View := ⟨152,
    0xfffea78fcaaffdfffbfff7ffefffdfffbfff7f,
    0xaaaaa28b4aa75d5ebabd757aeaf5d5ebabd757,
    0x3010300010100000301030001010000030103000101⟩

private theorem present5 : link presentAt4 presentAt5 (Twin.selectorBits >>> 512) 128=true := by
  decide +kernel

private def presentAt6 : View := ⟨170,
    0x3f7f53d73f9f9f8f3f1e7e3cfc79f8f3f1e7e3cfc79,
    0x2b5751552e9696852d0a5a14b4296852d0a5a14b429,
    0x200004000000040000000000000000002000000⟩

private theorem present6 : link presentAt5 presentAt6 (Twin.selectorBits >>> 640) 128=true := by
  decide +kernel

private def presentAt7 : View := ⟨184,
    0x7774f550faeff5dfebbfd77faeff5dfebbfd77faeff5df,
    0x33345550baa5754aea95d52baa5754aea95d52baa5754a,
    0x1400500010000000140000000000000004004000100⟩

private theorem present7 : link presentAt6 presentAt7 (Twin.selectorBits >>> 768) 128=true := by
  decide +kernel

private def presentAt8 : View := ⟨202,
    0x27bbfd57f9dff97ff2ffe5ffcbff97ff2ffe5ffcbff97ff2ffe,
    0x229ad555594ea95552aaa5554aaa95552aaa5554aaa95552aaa,
    0x2000300010000000200000000000000000002000000⟩

private theorem present8 : link presentAt7 presentAt8 (Twin.selectorBits >>> 896) 128=true := by
  decide +kernel

private def presentAt9 : View := ⟨223,
    0x7df9ffe29fff7f3ee3ddc7bb8f771eee3ddc7bb8f771eee3ddc7bb8f,
    0x3ce95d6295ab2b1662ccc5998b3316662ccc5998b3316662ccc5998b,
    0x10000000100000000000000000400000000⟩

private theorem present9 : link presentAt8 presentAt9 (Twin.selectorBits >>> 1024) 128=true := by
  decide +kernel

private def presentAt10 : View := ⟨242,
    0x397ffe2bbc55dfbf5faabf557eaafd55faabf557eaafd55faabf557eaafd5,
    0x295556299454ca9556aaad555aaab5556aaad555aaab5556aaad555aaab55,
    0x6420600004200000642000000000000004206000042⟩

private theorem present10 : link presentAt9 presentAt10 (Twin.selectorBits >>> 1152) 128=true := by
  decide +kernel

private def presentAt11 : View := ⟨263,
    0x55fff3dfafcf7f3f4e7e9cfd39fa73f4e7e9cfd39fa73f4e7e9cfd39fa73f4e7e9,
    0x555ad2caab4b352d4a5a94b5296a52d4a5a94b5296a52d4a5a94b5296a52d4a5a9,
    0x1010300030100000101000000000000000102000301⟩

private theorem present11 : link presentAt10 presentAt11 (Twin.selectorBits >>> 1280) 128=true := by
  decide +kernel

private def presentAt12 : View := ⟨282,
    0x37f4ef557fffabf15c57f8aff15fe2bfc57f8aff15fe2bfc57f8aff15fe2bfc57f8aff1,
    0x3574a5553ad6aab14c5358a6b14d629ac5358a6b14d629ac5358a6b14d629ac5358a6b1,
    0x20000000040000000000000000000000200⟩

private theorem present12 : link presentAt11 presentAt12 (Twin.selectorBits >>> 1408) 128=true := by
  decide +kernel

private def presentAt13 : View := ⟨303,
    0x5dffe7baa1fbbbfebbbfd0faa1f543ea87d50faa1f543ea87d50faa1f543ea87d50faa1f543e,
    0x4cfaa29aa1699956a9ab50baa17542ea85d50baa17542ea85d50baa17542ea85d50baa17542e,
    0x7400700034000000740000000000000004007000340⟩

private theorem present13 : link presentAt12 presentAt13 (Twin.selectorBits >>> 1536) 128=true := by
  decide +kernel

private theorem present14 : finalCheck presentAt13 (train pulse common (offset true)) (Twin.selectorBits >>> 1664) 23=true := by
  decide +kernel

private theorem presentDone : Checked (image (residual true true)) (train pulse common (offset true)) Twin.selectorBits 1687 :=
  (Bundle.glue present1
    (Bundle.glue present2
    (Bundle.glue present3
    (Bundle.glue present4
    (Bundle.glue present5
    (Bundle.glue present6
    (Bundle.glue present7
    (Bundle.glue present8
    (Bundle.glue present9
    (Bundle.glue present10
    (Bundle.glue present11
    (Bundle.glue present12
    (Bundle.glue present13
    (endBlock present14))))))))))))))

variable {x s : Tape} {n i j B : Nat} {b a : Bool}

theorem merge (h : At x n (train pulse (residual b true) j)) (w : Window x n 1687 Twin.selector) :
    At x (n+1687) (train pulse common (j+offset b)) := by
  apply certifiedTrain stable _ h w
  cases b
  · exact absentDone
  exact presentDone

theorem trim (h : At x n (train pulse common j)) : At x n (Short.line j) := by
  induction j generalizing x with
  | zero => exact (At.take (a:=Short.mark) (b:=common.drop 14) h).1
  | succ j ih =>
    obtain ⟨q,t⟩ := At.take (a:=pulse) (b:=train pulse common j) h
    exact q.extend (ih t)

theorem transfer (p : Reread.Ready x n (B+i) j a (layout s)) :
    Ahead (steps x 28) (n+3002) (B+137+credit i j) ∧
    At (steps x 28) (n+3002) (train pulse common (35+j)) ∧
    drop (steps x 28) (n+3002)=s := by
  obtain ⟨u,t⟩ := p.across
  obtain ⟨w,r⟩ := Stage.unpack t
  have pulseIn : At (steps x 28) (n+1315) pulse :=
    (At.take (a:=pulse) (b:=train pulse (residual (j != 0) true)
      (j+reserve (j != 0)+2)) u.backward).1
  have g := Twin.FrontSelect.active (by omega) pulseIn (AndWave.exactFront u.forward) w
  have e := merge u.backward w
  rw [show 52+B+credit i j+9+76=B+137+credit i j by omega] at g
  rw [show j+reserve (j != 0)+3+offset (j != 0)=35+j by
        cases j <;> simp [offset,reserve] <;> omega] at e
  exact ⟨g,e,r⟩

theorem joint (p : Reread.Ready x n (B+i) j a (layout s)) (l : Rear.cost j≤i) :
    Ahead (steps x 28) (n+3002) (B+138+(i-Rear.cost j)) ∧
    At (steps x 28) (n+3002) (train pulse common (35+j)) ∧
    drop (steps x 28) (n+3002)=s := by
  rw [show B+138+(i-Rear.cost j)=B+137+credit i j by
    cases j <;> simp [credit,Rear.cost] at l ⊢ <;> omega]
  exact transfer p

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
