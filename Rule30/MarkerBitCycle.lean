import Rule30.MarkerBitTurn
namespace Rule30.Marker.Bit
open Center.Masks

private def lanes := 0x26b7ec2b32dc0dcf0c0cd23c1341ec005cdc12050c0bd83c0a9bec2e66dc336b0c21d63c2945ec3c00dc01690c15543c18f7ec3cf2dc1d0f0c33123c3201ec399cdc2ac50c3e183c03dbec3ea6dc082b0c3c163c1285ec14c0dc06a90c1c943c0cb7ec1532dc3fcf0c12d23c1541ec2e5cdc34050c05d83c209bec1466dc1d6b0c03d63c1345ec0600dc3b690c03543c02f7ec12f2dc270f0c19123c1c01ec339cdc24c50c30183c1ddbec3ca6dc3a2b0c1e163c3085ec1ac0dc0ca90c0e943c36b7ec1b32dc1dcf0c3cd23c0341ec105cdc22050c1bd83c1a9bec3e66dc236b0c11d63c1945ec2c00dc11690c05543c28f7ec2cf2dc2d0f0c03123c0201ec299cdc3ac50c0e183c13dbec0ea6dc182b0c2c163c0285ec04c0dc36a90c0c943c1cb7ec2532dc0fcf0c22d23c2541ec1e5cdc04050c35d83c309bec2466dc0d6b0c13d63c2345ec3600dc2b690c13543c12f7ec02f2dc370f0c29123c0c01ec239cdc14c50c00183c0ddbec2ca6dc0a2b0c0e163c0085ec0ac0dc1ca90c3e943c06b7ec0b32dc2dcf0c2cd23c3341ec205cdc32050c2bd83c2a9bec0e66dc136b0c01d63c0945ec1c00dc21690c35543c38f7ec1cf2dc3d0f0c13123c1201ec199cdc0ac50c1e183c23dbec1ea6dc282b0c1c163c3285ec34c0dc26a90c3c943c2cb7ec3532dc1fcf0c32d23c3541ec0e5cdc14050c25d83c009bec3466dc3d6b0c23d63c3345ec2600dc1b690c23543c22f7ec32f2dc070f0c39123c3c01ec139cdc04c50c10183c3ddbec1ca6dc1a2b0c3e163c1085ec3ac0dc2ca90c2e943c16b7ec3b32dc3dcf0c1cd23c2341ec305cdc02050c3bd83c3a9bec1e66dc036b0c31d63c3945ec0c00dc31690c25543c08f7ec0cf2dc0d0f0c23123c2201ec099cdc1ac50c2e183c33dbec2ea6dc382b0c0c163c2285ec24c0dc16a90c2c943c3cb7ec0532dc2fcf0c02d23c0541ec3e5cdc24050c15d83c109bec0466dc2d6b0c33d63c0345ec1600dc0b690c33543c32f7ec22f2dc170f0c09123c2c01ec039cdc34c50c20183c2ddbec0ca6dc2a2b0c2e163c2085ec2ac0dc3ca90c1e943c
private def stream := 0x99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e99a64e73a673939399999a766730d937339c369cccccd99993a669939ce99ce4e4e666669d99cc364dcce70da73333366664e
private def keep := repeatBlock 24 (2^22-1) 8

private def update (t u : Nat) :=
  let g := repeatBlock 24 ((stream >>> (2*t)) &&& 3) 8
  let z := ((u &&& keep) <<< 2) ||| g
  (u ^^^ (z ||| z >>> 1)) &&& keep

private def block : Nat → Nat
  | 0 => lanes
  | t+1 => update t (block t)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem check : block 1010=(lanes >>> 24) ||| (0x1e943c <<< (24*255)) := by rfl

open RightMemory Cascade Motion

def ghost (t : Nat) (i : Int) :=
  col (9*(101-(t/10)%101)+(41+i).toNat-t%10) (t%10)

theorem ghost_repeat (t : Nat) (i : Int) : ghost (t+1010) i=ghost t i := by
  rw [ghost,ghost,show (t+1010)/10%101=t/10%101 by omega,
    show (t+1010)%10=t%10 by omega]

def train (v : Tape) : Nat → Int → Bool
  | 0,i => if i<0 then ghost 0 i else v i.toNat
  | t+1,i => if i<0 then ghost (t+1) i else
      localRule (train v t i) (train v t (i-1)) (train v t (i-2))

theorem train_ghost (v : Tape) (t : Nat) (i : Int) (hi : i<0) :
    train v t i=ghost t i := by
  cases t <;> rw [train,if_pos hi]

private def index (q r j : Nat) := (9*(101-q)+j-r)%101

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem trace : ∀ q : Fin 101, ∀ r : Fin 10,
    stream.testBit (2*(10*q.val+r.val)) =
      RightMemory.col (index q.val r.val 39) r.val ∧
    stream.testBit (2*(10*q.val+r.val)+1) =
      RightMemory.col (index q.val r.val 40) r.val := by decide +kernel

private theorem pair (t : Nat) (ht : t<1010) :
    stream.testBit (2*t)=ghost t (-2) ∧ stream.testBit (2*t+1)=ghost t (-1) := by
  have e := trace ⟨t/10,by omega⟩ ⟨t%10,by omega⟩
  simp only [index,show 10*(t/10)+t%10=t by omega,←mod_col] at e
  rw [ghost,ghost,show t/10%101=t/10 by omega]
  exact e

private theorem kept (r i : Nat) (hr : r<256) (hi : i<24) :
    keep.testBit (24*r+i)=decide (i<22) := by
  rw [keep,repeat_bit,decide_eq_true (by omega : 24*r+i<24*2^8),Bool.true_and,
    Nat.testBit_two_pow_sub_one,show (24*r+i)%24=i by omega]

private def pack (t u : Nat) :=
  ((u &&& keep) <<< 2) ||| repeatBlock 24 ((stream >>> (2*t)) &&& 3) 8

private theorem pack_bit (t u r i : Nat) (hr : r<256) (hi : i<23) :
    (pack t u).testBit (24*r+i) =
      if i<2 then stream.testBit (2*t+i) else u.testBit (24*r+(i-2)) := by
  rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft,repeat_bit,
    decide_eq_true (by omega : 24*r+i<24*2^8),Bool.true_and,show (24*r+i)%24=i by omega,
    Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight]
  have low : (3:Nat).testBit i=decide (i<2) :=
    Nat.testBit_two_pow_sub_one 2 i
  rw [low]
  by_cases small : i<2
  · rw [if_pos small,decide_eq_true small,Bool.and_true]
    by_cases at0 : r=0
    · rw [decide_eq_false (by omega : ¬2≤24*r+i)]
      simp
    rw [show 24*r+i-2=24*(r-1)+(i+22) by omega,kept _ _ (by omega) (by omega),
      decide_eq_false (by omega : ¬i+22<22)]
    simp
  rw [if_neg small,decide_eq_false small,decide_eq_true (by omega : 2≤24*r+i),
    show 24*r+i-2=24*r+(i-2) by omega,kept _ _ hr (by omega),
    decide_eq_true (by omega : i-2<22)]
  simp

private theorem initial : ∀ i : Fin 22, lanes.testBit i.val=(0x1e943c:Nat).testBit i.val :=
  by decide +kernel

set_option exponentiation.threshold 6500 in
private theorem rotation (r i : Nat) (hr : r<256) (hi : i<22) :
    (block 1010).testBit (24*r+i)=lanes.testBit (24*((r+1)%256)+i) := by
  rw [check,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases endp : r=255
  · rw [show 24*r+i-24*255=i by omega,decide_eq_true (by omega : 24*255≤24*r+i),
      show 24*((r+1)%256)+i=i by omega,Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (show lanes<2^6144 by decide +kernel)
          (Nat.pow_le_pow_right (by decide) (show 6144≤24+(24*r+i) by omega)))]
    simp only [Bool.true_and,Bool.false_or]
    exact (initial ⟨i,hi⟩).symm
  rw [decide_eq_false (by omega : ¬24*255≤24*r+i),Bool.false_and,Bool.or_false,
    show 24+(24*r+i)=24*((r+1)%256)+i by omega]

open Motion
private theorem loop_ghost (a t : Nat) (i : Int) : ghost (1010*a+t) i=ghost t i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 1010*(a+1)+t=1010*a+t+1010 by omega,ghost_repeat,ih]

private theorem one_block (v : Tape) (r a : Nat) (hr : r<256)
    (start : ∀ i : Nat, i<22 → train v (1010*a) i=lanes.testBit (24*r+i))
    (t : Nat) (ht : t≤1010) (i : Nat) (hi : i<22) :
    train v (1010*a+t) i=(block t).testBit (24*r+i) := by
  induction t generalizing i with
  | zero => exact start i hi
  | succ t ih =>
    have prior (j : Nat) (hj : j<23) :
        train v (1010*a+t) (↑j-2)=(pack t (block t)).testBit (24*r+j) := by
      rw [pack_bit _ _ _ _ hr hj]
      split
      · rename_i lt
        rw [train_ghost _ _ _ (by omega),loop_ghost]
        match j with
        | 0 => exact (pair t (by omega)).1.symm
        | 1 => exact (pair t (by omega)).2.symm
        | _+2 => omega
      rw [show (j:Int)-2=↑(j-2:Nat) by omega]
      exact ih (by omega) _ (by omega)
    rw [←Nat.add_assoc,train,if_neg (by omega : ¬(i:Int)<0),ih (by omega) _ hi,
      prior i (by omega),show (i:Int)-1=↑(i+1:Nat)-2 by omega,prior _ (by omega),block]
    change _ = (((block t) ^^^ ((pack t (block t)) ||| (pack t (block t) >>> 1))) &&&
      keep).testBit (24*r+i)
    rw [Nat.testBit_and,kept _ _ hr (by omega),decide_eq_true hi,Bool.and_true,
      Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      show 1+(24*r+i)=24*r+(i+1) by omega,localRule,Bool.or_comm]

def inputWord (i : Nat) := (0x1e943c:Nat).testBit i

private theorem packet_phase (a i : Nat) (hi : i<22) :
    train inputWord (1010*a) i=lanes.testBit (24*(a%256)+i) := by
  induction a generalizing i with
  | zero =>
    rw [Nat.mul_zero,train,if_neg (by omega : ¬(i:Int)<0),
      show (i:Int).toNat=i by omega,inputWord,show 24*(0%256)+i=i by omega]
    exact (initial ⟨i,hi⟩).symm
  | succ a ih =>
    rw [Nat.mul_succ,one_block inputWord (a%256) _ (by omega) ih _ (by omega) _ hi,
      rotation _ _ (by omega) hi,show (a%256+1)%256=(a+1)%256 by omega]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem arrive : ∀ i : Fin 22, (block 370).testBit (24*13+i.val)=
    constant.testBit (11+i.val) := by decide +kernel

def count (n : Nat) := 1350+25856*n

theorem last (n i : Nat) (hi : i<22) :
    train inputWord (10*count n) i=constant.testBit (11+i) := by
  let a := 13+256*n
  rw [show 10*count n=1010*a+370 by unfold count a;omega,
    one_block inputWord (a%256) a (by omega) (packet_phase a) _ (by omega) _ hi,
    show a%256=13 by unfold a;omega]
  exact arrive ⟨_,hi⟩

end Rule30.Marker.Bit
