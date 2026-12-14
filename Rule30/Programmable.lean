import Rule30.Plan.Packed

/-! A 48-site autonomous three-input gate or a pair of two-input gates.
A 43-site program returns every 2048 ticks. In the paired mode, one
computed value is read by the other gate on the following turn. -/
namespace Rule30.Programmable
open Plan.Packed

/-- Column j of 256 programs. The low bit selects operation zero. -/
def column : Bool → Nat → Nat
  | false, 0 => 0x570d9b6d1d954f212a0fd5be48410ad8a8349f9da3daa41e799481088383d97a
  | false, 1 => 0x707944464767cbb7023a4b37c699b83d6144e99c318bfcd110e7e0024e0842ae
  | false, 2 => 0xf035a1c14e7460355a6b76de5be47446284c5b022f5bacb173e314c90267d2da
  | false, 3 => 0x5137b1ead2e8ac5a5207c3d253058a4c82fc4212764da2c9b11a68cf0153cade
  | false, 4 => 0x6147b5b4dec5e86e648381983bd5eac945806cc11e002e72b20167ce4dc66d9c
  | false, 5 => 0x4eda7595244900e812ac837a0fe05b3f68886f47237fb83de9e1c0efbe03e43a
  | false, 6 => 0x9d3d01d5d27152f938e9272474f5d888b6dceb7421cba64be37c0053b400df7c
  | false, 7 => 0x02e962bf008346baabdb54cdd791200ceac31281f8c1345508127df329fa930f
  | false, 8 => 0x9ed846dd6a5c04d073ecdfa853500c3a9251cfa3beb63d768a5a92734d8ed576
  | false, 9 => 0x646faac9981e2d5b9e57003d585330cd68f13d1e5e1022e9c7a5ee7b2ea895dc
  | false, 10 => 0x14c8ea2eac17e2dac20fb5c99db7dccfcc65c508780c0039ccd28c1b77a6a37a
  | false, 11 => 0x6137dbfc34db26b68ac676c01b5cb6f02e8a5501ee06137e0e3112154903e322
  | false, 12 => 0x7d03c72c1aa86c401e21808607685a4ca87a5eab1958b640d5f7c89e09e3c62f
  | false, 13 => 0x5a2116a61bb940e7f988268d7a9687f11ca20b2ca30a0c9fb03ea1b4ab21f668
  | false, 14 => 0x6a3141b005c482f53a8b17ca56e2e82f69fc096fb08e83f41dd4eb32f2407b84
  | false, 15 => 0x7e37d940ef4386df752e577c23fc801fe2d86a61a69bc6c5fc415281bb0acdfa
  | false, 16 => 0xd65b57fd985a50c9a7ccaeb45f5ffa1c0c23d2404cb52645b33894149deb9f78
  | false, 17 => 0x76e955c60cae019fbfbc916109d946b41b36baac1f0baa6ef8827935c973d6fe
  | false, 18 => 0x32dc259d49b3cb01facef0d49d137972cceeb9abb10c033d8e818e16970f5a4e
  | false, 19 => 0x0192021493a12ea6da63c0181db2f66992dc780ab386b2694fa0dc4030c94190
  | false, 20 => 0x64365a7d21a24e46db6ed04031bebe0932d77988f1d2d4604250cee18c882004
  | false, 21 => 0x40169441106b2d1294447adc6d365a498430411638c412c92406de48b6a86886
  | false, 22 => 0x60141044904b24a0916c200e2c340420121b6500004084006530c421a0a10896
  | false, 23 => 0x41021364840844a2930031de00008068005961a24b54a2082800420120e14896
  | false, 24 => 0x0892116d804820a48361324e00004001841860224b4c24812810d421b4610116
  | false, 25 => 0x61161309821a2c26006532546430844096136c20031ca2286c00560000602000
  | false, 26 => 0x4016004084414086034911ca2494480804434da0195602a808900c20a0c02880
  | false, 27 => 0x4882926180092826102912d02484c00804004820485a04a82d00920094a06000
  | false, 28 => 0x28008125965120a4110131dc68844860804940025a4e80800d909a00b4002000
  | false, 29 => 0x28009061945264809304219e4ca00860804004825942a60001209a00b4c04000
  | false, 30 => 0x01960369144a0880136c31de4ca0cc60961268225b5aa6a061a0de00b4e04000
  | false, 31 => 0x0080104100134426020d02120434406880190182014406880d10522014406880
  | false, 32 => 0x48801044000040000208020004000800000804a0100820000c00080000000000
  | false, 33 => 0x0880114412106420020802082800000080484480020000000ca0000020000000
  | false, 34 => 0x0880810400100420800002080000000080000400020000000420000020000000
  | false, 35 => 0x4880810400120420010412480420480000120420124820800420480020800000
  | false, 36 => 0x2880000000000000000000000000000080000000000000000000000000000000
  | false, 37 => 0x2880800000000000800000000000000080000000000000000000000000000000
  | false, 38 => 0x4000000080000000000000000000000080000000000000000000000000000000
  | false, 39 => 0x0080000080000000000000000000000000000000000000000000000000000000
  | false, 40 => 0x4800800080000000000000000000000000000000000000000000000000000000
  | false, 41 => 0x4800800080000000000000000000000000000000000000000000000000000000
  | false, 42 => 0x6880800080000000800000000000000080000000000000000000000000000000
  | true, 0 => 0xab15be7a9c7f1ef8241dcfb2130c544fc81495f0f9867e69e454842d2d1610d8
  | true, 1 => 0xab99a97b397b0fdec62d16ebc94d5156256aac7f5936d030eeefd40b22402092
  | true, 2 => 0x9104c3a700802e0ba33a0a557da9f1e294a754071e39896ab75f7d6ba2b2f012
  | true, 3 => 0x97ef354acd02fb265e331edc330dab22658213907381de3c8900f4e4925a03a8
  | true, 4 => 0x7ead500a1956760aabe48289811f501b7b6bf18856737f042f7305053b9103de
  | true, 5 => 0xa08827cac3a8b1e797d19d27675dc8bb1192da297e857b70964cf69d0d0b4344
  | true, 6 => 0x40a1366c364905e08e8cda4797a5c0221550d909e899e0e0881704bc058abcec
  | true, 7 => 0x071efb3ca884c8d76a01538107d27f93af7c39cd57ae77c76236d0c936b53ac7
  | true, 8 => 0x1a655bc4fb2548920f7975f297ad4b36deafa5cb2c1544e283ee03f208b6f176
  | true, 9 => 0x2a7e872dd4f0805ccca2b6b6b34fdad186051c7b197fb5c544a2aa33d3d1629c
  | true, 10 => 0x8c0cc2d6f3a47724d5bf2e6c97048473794c2f9c239c77ffd2aed39e0d1e3254
  | true, 11 => 0xdade5e69749c80e0dc9274d7a54f54763177b5b89bb46cfdeb7e4955be573206
  | true, 12 => 0x2140e02313dd9a6186b539adba9bf616c6feef3ef211fa969e93d1cdcd2c3815
  | true, 13 => 0xe7b617fc8f65539a1712ffde61c4aff657db51285f3f75b86654cc7cbc252366
  | true, 14 => 0x96e921a2f1bd843a67658b0f83c969016584f5a9f6af69b6ec37cc036d046344
  | true, 15 => 0x7bde0cc26bfe7399aed87f63e04a8aa1775a94c3ae939b61625c41d38ac14b50
  | true, 16 => 0x3848ce7f7d3b52ecc892b6fbe0c4daa955317faebf7d7f79f74447a8e6c5ffee
  | true, 17 => 0xd67fda4392e97ad81dd4baeb21c4c42198b87bac96fb4db13b54a88124a73a5e
  | true, 18 => 0x7ac8d96674747e4d02b3ba4e1a49c8b699871ecf96ca488413e9441040103a4e
  | true, 19 => 0x124e36df2015a9344edee19088903ade9920e082a194736a8d1057cc5e484104
  | true, 20 => 0x2800820d21a921129c5e688045224c854c3000b208840db1498625b36ca54810
  | true, 21 => 0x6192cfbb17b8218643006db624a040a4a369640005b660000184a916c1926884
  | true, 22 => 0x2194d6c676ec08960aca691609860816b81b6d060996a9b66084658425044016
  | true, 23 => 0x00903264820d09948a7369966cb40016141e69926996c1a44014048004004112
  | true, 24 => 0x0000978537e42986c01a68806ca04924843b6ca068800924688044968c924986
  | true, 25 => 0x21025fdf7b5e491673da68806ca06820f3fa6ca0688068802184e08028800016
  | true, 26 => 0x4084b7ecb7ec48125e5a000005360820525b0536000048a02194c80024000816
  | true, 27 => 0x0000b6e936e94912de6d00000000a0125e6d0000000000922196098481040116
  | true, 28 => 0x0000a4a1a4a10100cc25000000000080cc250000000000000010400048004000
  | true, 29 => 0x699684218421010484250000000080208c2500000000a0a00000cc0084004000
  | true, 30 => 0x000080208020010084000000000068808c0000000000e8000012e080e8806880
  | true, 31 => 0x0000000000000104000000000000a080000000000000a0000000400048000000
  | true, 32 => 0x0000000000000000000000000000208000000000000020800012480048000000
  | true, 33 => 0x0000000000000000000000000000000000000000000000000012000000000000
  | true, 34 => 0x0000000000000104000000000000800000000000000080000012800080000000
  | true, 35 => 0x0000000000000000000000000000000000000000000000000000000000000000
  | true, 36 => 0x0000000000000000000000000000000000000000000000000000000000000000
  | true, 37 => 0x0000000000000000000000000000000000000000000000000000000000000000
  | true, 38 => 0x0000000000000000000000000000000000000000000000000000000000000000
  | true, 39 => 0x0000000000000000000000000000000000000000000000000000000000000000
  | true, 40 => 0x0000000000000000000000000000000000000000000000000000000000000000
  | true, 41 => 0x0000000000000000000000000000000000000000000000000000000000000000
  | true, 42 => 0x0000000000000000000000000000000000000000000000000000000000000000
  | _, _ => 0

def program (dual : Bool) (f i : Nat) := decide (i < 43) && (column dual i).testBit f

def blocks (w : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => join w n (blocks w f n) (f n)

def cell (dual : Bool) : Nat → Nat → Nat
  | 0, _ => 0xffff0000
  | 1, _ => 0xff00ff00
  | 2, _ => 0xf0f0f0f0
  | 3, _ => 0xcccccccc
  | 4, _ => 0xaaaaaaaa
  | i+5, f => if program dual f i then 0xffffffff else 0

def address (a b c : Bool) := a.toNat + 2*b.toNat + 4*c.toNat

def upper (dual : Bool) (f : Nat) (a b : Bool) :=
  dual && f.testBit (address a b true)

def lower (dual : Bool) (f : Nat) (a b c d : Bool) :=
  f.testBit (if dual then address b d false else address a b c)

-- Spread one byte of eight instruction bits into eight groups of 32 equal bits.
-- This reduces the cost of constructing the packed seed in the kernel.
-- spread_bit proves the multiplication and mask formula for all 256 bytes.
private def repeat8 := 0x100000001000000010000000100000001000000010000000100000001

private def spread (x : Nat) := ((x*0x2000000040000000800000010000000200000004000000080000001) &&& repeat8) * 0xffffffff

private def group (dual : Bool) (i k : Nat) :=
  if i < 5 then cell dual i 0 * repeat8
  else spread (((column dual (i-5)) >>> (8*k)) % 256)

def seed (dual : Bool) :=
  join 8192 48 (blocks 8192 (fun i => blocks 256 (group dual i) 32) 48) 0

def flipZ (dual : Bool) (f : Nat) :=
  pack (fun k => lower dual f (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3)) 32

def flipD (dual : Bool) (f : Nat) :=
  pack (fun k => upper dual f (k.testBit 0) (k.testBit 1)) 32

def answers (dual : Bool) :=
  join 8192 1 (blocks 32 (flipZ dual) 256)
    (join 8192 1 (blocks 32 (flipD dual) 256) 0)

def stepN (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => stepN (update 8192 r) t

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem verified (dual : Bool) :
    stepN (seed dual) 2048 = seed dual ^^^ answers dual := by
  cases dual <;> decide +kernel

def layout (dual : Bool) (f : Fin 256) (a b c d z : Bool) : Nat → Bool
  | 0 => z
  | 1 => d
  | 2 => c
  | 3 => b
  | 4 => a
  | i+5 => program dual f.val i

/-- The low bit of the address is stored to the right. The left tail,
including every previously written site to the left, is arbitrary. -/
def Placed (x : Row) (o : Int) (dual : Bool) (f : Fin 256) (a b c d z : Bool) :=
  ∀ i : Nat, x (o+i) = layout dual f a b c d z i

private theorem blocks_bit (w : Nat) (f : Nat → Nat) {k j n : Nat}
    (hk : k < n) (hj : j < w) :
    bit w (blocks w f n) k j = (f k).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks]
    by_cases lt : k < n
    · rw [join_left hj lt, ih lt]
    rw [show k = n by omega, join_right (Nat.le_refl _)]
    simp [bit]

private def lane (a b c d z : Bool) := address a b c + 8*d.toNat + 16*z.toNat

private theorem lane_bound (a b c d z : Bool) : lane a b c d z < 32 := by
  decide +revert +kernel

private theorem spread_bit (n : Fin 256) (i : Fin 8) (j : Nat) (hj : j < 32) :
    (spread n.val).testBit (32*i.val+j) = n.val.testBit i.val := by
  have eq (x : Fin 256) : spread x.val =
      blocks 32 (fun k => if x.val.testBit k then 0xffffffff else 0) 8 := by
    decide +revert +kernel
  rw [eq]
  change bit 32 _ i.val j = _
  rw [blocks_bit _ _ i.isLt hj]
  have full (l : Fin 32) : (0xffffffff:Nat).testBit l.val = true := by decide +revert +kernel
  split
  · rename_i h; rw [h]; exact full ⟨_,hj⟩
  · rename_i h; simp [h]

private theorem seed_bit (dual : Bool) (f : Fin 256) (a b c d z : Bool) (i : Nat) :
    bit 8192 (seed dual) i (32*f.val+lane a b c d z) = layout dual f a b c d z i := by
  have l := lane_bound a b c d z
  by_cases low : i < 48
  · rw [seed, join_left (by omega) low, blocks_bit _ _ low (by omega)]
    rw [show 32*f.val+lane a b c d z =
        256*(f.val/8)+(32*(f.val%8)+lane a b c d z) by omega]
    change bit 256 (blocks 256 (group dual i) 32) (f.val/8)
      (32*(f.val%8)+lane a b c d z) = _
    rw [blocks_bit _ _ (by omega) (by omega),group]
    split
    · rename_i front
      have start (i : Fin 5) (k : Fin 8) (u v w x y : Bool) :
          (cell false i.val 0 * repeat8).testBit (32*k.val+lane u v w x y) =
            layout false ⟨0, by decide⟩ u v w x y i.val := by
        decide +revert +kernel
      have h := start ⟨i,front⟩ ⟨f.val%8,by omega⟩ a b c d z
      rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl <;> exact h
    rw [spread_bit ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ _ l]
    rename_i front
    rw [show i = i-5+5 by omega,layout,Nat.add_sub_cancel]
    simp only [program,show i-5 < 43 by omega,decide_true,Bool.true_and]
    change ((column dual (i-5) >>> (8*(f.val/8))) % 2^8).testBit _ = _
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [show f.val%8 < 8 by omega, show 8*(f.val/8)+f.val%8=f.val by omega]
  rw [seed, join_right (by omega), show i = i-5+5 by omega,layout]
  simp [bit,program,show ¬i-5 < 43 by omega]

private theorem answer_bit (dual : Bool) (f : Fin 256) (a b c d z : Bool) (i : Nat) :
    bit 8192 (answers dual) i (32*f.val+lane a b c d z) =
      if i = 0 then lower dual f.val a b c d else
      if i = 1 then upper dual f.val a b else false := by
  have l := lane_bound a b c d z
  have k : 32*f.val + lane a b c d z < 8192 := by omega
  have r (u v w x y : Bool) :
      (lane u v w x y).testBit 0 = u ∧ (lane u v w x y).testBit 1 = v ∧
      (lane u v w x y).testBit 2 = w ∧ (lane u v w x y).testBit 3 = x := by
    decide +revert +kernel
  obtain ⟨ra,rb,rc,rd⟩ := r a b c d z
  rw [answers]
  split
  · rename_i eq
    rw [eq, join_left k (by decide)]
    simp only [bit,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    change bit 32 (blocks 32 (flipZ dual) 256) f.val (lane a b c d z) = _
    rw [blocks_bit _ _ f.isLt l, flipZ,pack_bit]
    simp only [l, decide_true, Bool.true_and,ra,rb,rc,rd]
  rw [join_right (by omega)]
  split
  · rename_i eq
    rw [eq, join_left k (by decide)]
    simp only [bit,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    change bit 32 (blocks 32 (flipD dual) 256) f.val (lane a b c d z) = _
    rw [blocks_bit _ _ f.isLt l, flipD,pack_bit]
    simp only [l, decide_true, Bool.true_and,ra,rb]
  rw [join_right (by omega)]
  simp [bit]

private theorem simulate {r j : Nat} {x : Row} {o : Int}
    (h : ∀ i : Nat, bit 8192 r i j = x (o+i)) (t i : Nat) :
    bit 8192 (stepN r t) i j = run x t (o+t+i) := by
  induction t generalizing x o r with
  | zero => simpa [stepN,run] using h i
  | succ t ih =>
    rw [stepN,show t+1=1+t by omega, run_add,
      show o+↑(1+t)+i = o+1+↑t+i by omega]
    apply ih
    intro k
    rw [update_bit,h,h,h,run]
    simp only [step,run]
    congr 1 <;> congr 1 <;> omega

variable {x : Row} {o : Int} {dual : Bool} {f : Fin 256} {a b c d z : Bool}

theorem Placed.once (h : Placed x o dual f a b c d z) :
    Placed (run x 2048) (o+2048) dual f a b c
      (d ^^ upper dual f.val a b) (z ^^ lower dual f.val a b c d) := by
  intro i
  have key (j : Nat) :=
    (seed_bit dual f a b c d z j).trans (h j).symm
  rw [show (2048:Int) = ↑(2048:Nat) by rfl, ← simulate key 2048 i, verified]
  have splitBit (r s lane : Nat) : bit 8192 (r ^^^ s) i lane =
      (bit 8192 r i lane ^^ bit 8192 s i lane) := Nat.testBit_xor _ _ _
  rw [splitBit, seed_bit, answer_bit]
  match i with
  | 0 => rfl
  | 1 => simp [layout]
  | 2 => simp [layout]
  | 3 => simp [layout]
  | 4 => simp [layout]
  | _+5 => simp [layout]

abbrev Pair := Bool × Bool

def tick (dual : Bool) (f : Fin 256) (a b c : Bool) (s : Pair) : Pair :=
  (s.1 ^^ upper dual f.val a b, s.2 ^^ lower dual f.val a b c s.1)

def iterate (dual : Bool) (f : Fin 256) (a b c : Bool) (s : Pair) : Nat → Pair
  | 0 => s
  | n+1 => tick dual f a b c (iterate dual f a b c s n)

/-- Every 2048 ticks the entire program and the three read-only cells
come back. The two writable cells execute one further instruction. -/
theorem Placed.forever (h : Placed x o dual f a b c d z) (n : Nat) :
    let y := iterate dual f a b c (d,z) n
    Placed (run x (2048*n)) (o+↑(2048*n)) dual f a b c y.1 y.2 := by
  induction n with
  | zero =>
    simpa [run,iterate] using h
  | succ n ih =>
    rw [Nat.mul_succ, run_add, Int.natCast_add, ← Int.add_assoc]
    exact ih.once

/-- The canonical implementation has a blank left tail as well. -/
def init (dual : Bool) (f : Fin 256) (a b c d z : Bool) : Row := fun i =>
  if i < 0 then false else layout dual f a b c d z i.toNat

theorem prepared (dual : Bool) (f : Fin 256) (a b c d z : Bool) :
    Placed (init dual f a b c d z) 0 dual f a b c d z := by
  intro i
  simp [init]

theorem finite (dual : Bool) (f : Fin 256) (a b c d z : Bool) (i : Int)
    (out : i < 0 ∨ i ≥ 48) : init dual f a b c d z i = false := by
  unfold init
  split
  · rfl
  rw [show i.toNat = i.toNat-5+5 by omega,layout]
  simp [program,show ¬i.toNat-5 < 43 by omega]

def code (p : Bool → Bool → Bool → Bool) : Fin 256 :=
  ⟨pack (fun i => p (i.testBit 0) (i.testBit 1) (i.testBit 2)) 8, pack_lt ..⟩

theorem code_ok (p : Bool → Bool → Bool → Bool) (a b c d z : Bool) :
    tick false (code p) a b c (d,z) = (d,z ^^ p a b c) := by
  simp [tick,upper,lower,code,pack_bit]
  cases a <;> cases b <;> cases c <;> rfl

def pairCode (g h : Bool → Bool → Bool) : Fin 256 :=
  code (fun u v w => if w then g u v else h u v)

theorem pair_ok (g h : Bool → Bool → Bool) (a b c d z : Bool) :
    tick true (pairCode g h) a b c (d,z) = (d ^^ g a b, z ^^ h b d) := by
  simp [tick,upper,lower,pairCode,code,pack_bit]
  cases a <;> cases b <;> cases d <;> constructor <;> rfl

/-- The fifth cell reads the fourth cell's computed value on the next round. -/
theorem paired (g h : Bool → Bool → Bool) (a b c d z : Bool) :
    run (init true (pairCode g h) a b c d z) 4096 4096 =
      (z ^^ h b d ^^ h b (d ^^ g a b)) := by
  have eq := (prepared true (pairCode g h) a b c d z).forever 2 0
  simpa [layout,iterate,pair_ok] using eq

/-- A layout with both gates can retain four distinct phases, and no
choice of the two truth tables has more than four. -/
theorem four (dual : Bool) (f : Fin 256) (a b c d z : Bool) :
    iterate dual f a b c (d,z) 4 = (d,z) := by
  have rule (k l h : Bool) (d z : Bool) :
      let advance := fun s : Pair => (s.1 ^^ k,s.2 ^^ if s.1 then h else l)
      advance (advance (advance (advance (d,z)))) = (d,z) := by decide +revert
  have eq (i : Bool) : lower dual f.val a b c i =
      (if i then lower dual f.val a b c true else lower dual f.val a b c false) := by
    cases i <;> rfl
  have move (s : Pair) : tick dual f a b c s =
      (s.1 ^^ upper dual f.val a b,
        s.2 ^^ if s.1 then lower dual f.val a b c true else lower dual f.val a b c false) := by
    rw [tick,eq s.1]
  simp only [iterate,move]
  exact rule _ _ _ _ _

theorem counter (a b c : Bool) :
    let f := pairCode (fun _ _ => true) (fun _ y => y)
    let state := iterate true f a b c (false,false)
    state 0 = (false,false) ∧ state 1 = (true,false) ∧
    state 2 = (false,true) ∧ state 3 = (true,true) := by
  simp [iterate,pair_ok]

end Rule30.Programmable
