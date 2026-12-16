import Rule30.DoubleRelayBobbinTrackHeddleSplice

/-! Two stationary register values sustained for every round. The
low value uses an invariant on 36 cells. The high value needs only
the two sites immediately east of the register set on entry. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Hold
open Center.Reverse (word short crop)
set_option Elab.async false

def width (b : Bool) := if b then 8 else 36

/-- Complete periodic site-2 traces in increasing time order. -/
def out (b : Bool) (i : Nat) :=
  (if b then 0x3fd else 0x3c8 : Nat).testBit (i%11)

/-- Each list is closed under both possible new bits one tick later. -/
def field : Bool → Nat → List Nat
  | false, 0 =>
    [0x5570997a, 0xbef0997a, 0x15570997a, 0x1d570997a, 0x25570997a, 0x2bef0997a,
      0x35570997a, 0x4bef0997a, 0x55570997a, 0x5d570997a, 0x65570997a, 0x75570997a,
      0x85570997a, 0x8bef0997a, 0x95570997a, 0x9d570997a, 0xa5570997a, 0xabef0997a,
      0xb5570997a, 0xc5570997a, 0xcbef0997a, 0xd5570997a, 0xdd570997a, 0xebef0997a,
      0xf5570997a]
  | false, 1 =>
    [0xd519ef0b, 0x15519ef0b, 0x18219ef0b, 0x25519ef0b, 0x28219ef0b, 0x35519ef0b,
      0x3d519ef0b, 0x45519ef0b, 0x55519ef0b, 0x68219ef0b, 0x6d519ef0b, 0x78219ef0b,
      0x7d519ef0b, 0x8d519ef0b, 0x95519ef0b, 0x98219ef0b, 0xa5519ef0b, 0xa8219ef0b,
      0xb5519ef0b, 0xbd519ef0b, 0xc5519ef0b, 0xcd519ef0b, 0xd5519ef0b, 0xd8219ef0b,
      0xe5519ef0b, 0xe8219ef0b, 0xf5519ef0b, 0xf8219ef0b, 0xfd519ef0b]
  | false, 2 =>
    [0x55ae2199, 0xc72e2199, 0x155ae2199, 0x255ae2199, 0x2c72e2199, 0x355ae2199,
      0x3d5ae2199, 0x455ae2199, 0x4c72e2199, 0x555ae2199, 0x6c72e2199, 0x6d5ae2199,
      0x755ae2199, 0x7d5ae2199, 0x855ae2199, 0x8c72e2199, 0x955ae2199, 0xa55ae2199,
      0xac72e2199, 0xb55ae2199, 0xbd5ae2199, 0xc55ae2199, 0xd55ae2199, 0xec72e2199,
      0xed5ae2199, 0xf55ae2199, 0xfd5ae2199]
  | false, 3 =>
    [0x54a372ef, 0xd4a372ef, 0x154a372ef, 0x169e372ef, 0x254a372ef, 0x269e372ef,
      0x354a372ef, 0x454a372ef, 0x554a372ef, 0x669e372ef, 0x6d4a372ef, 0x769e372ef,
      0x7d4a372ef, 0x854a372ef, 0x8d4a372ef, 0x954a372ef, 0x969e372ef, 0xa54a372ef,
      0xa69e372ef, 0xb54a372ef, 0xbd4a372ef, 0xc54a372ef, 0xcd4a372ef, 0xd54a372ef,
      0xd69e372ef, 0xe69e372ef, 0xed4a372ef, 0xf54a372ef, 0xf69e372ef, 0xfd4a372ef]
  | false, 4 =>
    [0x57b51e21, 0xd7b51e21, 0x12e351e21, 0x157b51e21, 0x257b51e21, 0x32e351e21,
      0x357b51e21, 0x3ae351e21, 0x52e351e21, 0x557b51e21, 0x6d7b51e21, 0x757b51e21,
      0x7ae351e21, 0x7d7b51e21, 0x857b51e21, 0x8d7b51e21, 0x92e351e21, 0x957b51e21,
      0xa57b51e21, 0xb2e351e21, 0xb57b51e21, 0xbae351e21, 0xbd7b51e21, 0xcd7b51e21,
      0xd57b51e21, 0xed7b51e21, 0xf2e351e21, 0xf57b51e21, 0xfae351e21, 0xfd7b51e21]
  | false, 5 =>
    [0x5095a373, 0xa355a373, 0xd095a373, 0x15095a373, 0x1e355a373, 0x25095a373,
      0x35095a373, 0x3e355a373, 0x4a355a373, 0x55095a373, 0x5e355a373, 0x75095a373,
      0x7d095a373, 0x85095a373, 0x8a355a373, 0x8d095a373, 0x95095a373, 0x9e355a373,
      0xa5095a373, 0xb5095a373, 0xbd095a373, 0xbe355a373, 0xca355a373, 0xcd095a373,
      0xd5095a373, 0xde355a373, 0xf5095a373, 0xfd095a373, 0xfe355a373]
  | false, 6 =>
    [0x3554b51d, 0x59f4b51d, 0xd9f4b51d, 0x159f4b51d, 0x1b554b51d, 0x23554b51d,
      0x359f4b51d, 0x43554b51d, 0x559f4b51d, 0x759f4b51d, 0x7b554b51d, 0x7d9f4b51d,
      0x83554b51d, 0x859f4b51d, 0x8d9f4b51d, 0x959f4b51d, 0x9b554b51d, 0xa3554b51d,
      0xb59f4b51d, 0xbd9f4b51d, 0xc3554b51d, 0xcd9f4b51d, 0xd59f4b51d, 0xdb554b51d,
      0xe3554b51d, 0xf59f4b51d, 0xfb554b51d, 0xfd9f4b51d]
  | false, 7 =>
    [0x4e1795a5, 0x555795a5, 0x955795a5, 0xce1795a5, 0x14e1795a5, 0x2955795a5,
      0x34e1795a5, 0x3555795a5, 0x4955795a5, 0x54e1795a5, 0x6555795a5, 0x74e1795a5,
      0x7555795a5, 0x84e1795a5, 0x8555795a5, 0x8955795a5, 0x8ce1795a5, 0x94e1795a5,
      0xa955795a5, 0xb4e1795a5, 0xb555795a5, 0xc555795a5, 0xcce1795a5, 0xd4e1795a5,
      0xe555795a5, 0xe955795a5, 0xf4e1795a5, 0xf555795a5]
  | false, 8 =>
    [0xd550f4bc, 0xf330f4bc, 0x15550f4bc, 0x17330f4bc, 0x1f550f4bc, 0x2f550f4bc,
      0x37330f4bc, 0x3d550f4bc, 0x55550f4bc, 0x57330f4bc, 0x6d550f4bc, 0x6f550f4bc,
      0x77330f4bc, 0x7f550f4bc, 0x8d550f4bc, 0x8f330f4bc, 0x95550f4bc, 0x97330f4bc,
      0x9f550f4bc, 0xaf550f4bc, 0xb7330f4bc, 0xbd550f4bc, 0xcd550f4bc, 0xcf330f4bc,
      0xd5550f4bc, 0xd7330f4bc, 0xdf550f4bc, 0xef550f4bc, 0xf7330f4bc, 0xff550f4bc]
  | false, 9 =>
    [0x15591786, 0x11dd91786, 0x155591786, 0x215591786, 0x255591786, 0x31dd91786,
      0x355591786, 0x415591786, 0x455591786, 0x51dd91786, 0x555591786, 0x615591786,
      0x71dd91786, 0x755591786, 0x815591786, 0x855591786, 0x91dd91786, 0x955591786,
      0xa15591786, 0xa55591786, 0xb1dd91786, 0xb55591786, 0xc55591786, 0xd1dd91786,
      0xd55591786, 0xe15591786, 0xf1dd91786, 0xf55591786]
  | false, 10 =>
    [0x354fb0ca, 0x1554fb0ca, 0x1a44fb0ca, 0x3354fb0ca, 0x3554fb0ca, 0x3a44fb0ca,
      0x5554fb0ca, 0x5a44fb0ca, 0x6354fb0ca, 0x6d54fb0ca, 0x7354fb0ca, 0x7d54fb0ca,
      0x8354fb0ca, 0x9554fb0ca, 0x9a44fb0ca, 0xb354fb0ca, 0xb554fb0ca, 0xba44fb0ca,
      0xbd54fb0ca, 0xc354fb0ca, 0xcd54fb0ca, 0xd554fb0ca, 0xda44fb0ca, 0xe354fb0ca,
      0xed54fb0ca, 0xf354fb0ca, 0xf554fb0ca, 0xfa44fb0ca, 0xfd54fb0ca]
  | true, 0 =>
    [0x1e, 0x3e, 0x5e, 0x7e, 0x9e, 0xbe,
      0xde, 0xfe]
  | true, 1 =>
    [0x3, 0x23, 0x43, 0x83, 0xa3, 0xc3,
      0xe3]
  | true, 2 =>
    [0x5, 0x35, 0x65, 0x75, 0x85, 0xb5,
      0xc5, 0xe5, 0xf5]
  | true, 3 =>
    [0xd, 0x15, 0x3d, 0x55, 0x6d, 0x8d,
      0x95, 0xbd, 0xcd, 0xd5]
  | true, 4 =>
    [0x15, 0x25, 0x35, 0x45, 0x55, 0x75,
      0x85, 0x95, 0xa5, 0xb5, 0xc5, 0xd5,
      0xf5]
  | true, 5 =>
    [0x15, 0x35, 0x55, 0x6d, 0x7d, 0x95,
      0xb5, 0xbd, 0xcd, 0xd5, 0xed, 0xf5,
      0xfd]
  | true, 6 =>
    [0x5, 0x15, 0x25, 0x35, 0x55, 0x75,
      0x85, 0x95, 0xa5, 0xb5, 0xd5, 0xf5]
  | true, 7 =>
    [0xd, 0x15, 0x35, 0x55, 0x7d, 0x8d,
      0x95, 0xb5, 0xbd, 0xcd, 0xd5, 0xf5,
      0xfd]
  | true, 8 =>
    [0x4, 0x14, 0x34, 0x54, 0x74, 0x84,
      0x94, 0xb4, 0xd4, 0xf4]
  | true, 9 =>
    [0xe, 0x16, 0x36, 0x56, 0x8e, 0x96,
      0xb6, 0xce, 0xd6, 0xf6]
  | true, 10 =>
    [0x12, 0x32, 0x52, 0x72, 0x92, 0xb2,
      0xd2, 0xf2]
  | _, _ => []

def stepWord (b : Bool) (i z : Nat) :=
  Center.driven z ((pad i).testBit 2) % 2^(width b)

private def good (b : Bool) (i z : Nat) :=
  let f := field b ((i+1)%11)
  (z.testBit 2 == out b i) &&
  (i != 0 || (z.testBit 3 && z.testBit 4)) &&
  f.contains (stepWord b i z) &&
  f.contains (stepWord b i (z+2^width b))

set_option maxHeartbeats 4000000 in
private theorem checked : ∀b : Bool,∀j : Fin 11,
    (field b j.val).all (good b j.val)=true := by decide +kernel

def Safe (x : Row) (b : Bool) := Ready x ∧ word x 0 (width b) ∈ field b 0

variable {x : Row} {b : Bool} {i : Nat}

private theorem check (l : i<11) (g : word x 0 (width b) ∈ field b i) :
    x 2=out b i ∧ (i=0 → x 3=true ∧ x 4=true) ∧
    stepWord b i (word x 0 (width b)) ∈ field b ((i+1)%11) ∧
    stepWord b i (word x 0 (width b)+2^width b) ∈ field b ((i+1)%11) := by
  have a := List.all_eq_true.mp (checked b ⟨i,l⟩) _ g
  have u : 4<width b := by cases b <;> decide
  simp only [good,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,bne_iff_ne,
    List.contains_iff_mem] at a
  rw [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
    Center.word_bit _ _ u] at a
  exact ⟨a.1.1.1,fun z => a.1.1.2.resolve_left (fun f => f z),a.1.2,a.2⟩

private theorem lift (h : On x i) (l : i<11)
    (g : word x 0 (width b) ∈ field b i) :
    word (Rule30.step x) 0 (width b) ∈ field b ((i+1)%11) := by
  have w := Center.Masks.word_next x (-1) (width b)
  rw [show (-1+1:Int)=0 by decide,h.east] at w
  have e := crop x 0 (width b)
  obtain ⟨a,c⟩ := (check l g).2.2
  rw [w]
  by_cases u : word x 0 (width b+1)<2^width b
  · rw [Nat.mod_eq_of_lt u] at e
    rw [e]
    exact a
  have v := short x 0 (width b+1)
  rw [Nat.pow_succ] at v
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  rw [show word x 0 (width b+1)=word x 0 (width b)+2^width b by omega]
  exact c

theorem Safe.evolves (h : Safe x b) (t : Nat) :
    word (run x t) 0 (width b) ∈ field b (t%11) := by
  induction t with
  | zero => exact h.2
  | succ t ih =>
    rw [run,show (t+1)%11=(t%11+1)%11 by omega]
    exact lift (h.1.always t) (by omega) ih

theorem Safe.trace (h : Safe x b) (t : Nat) :
    sample x t=out b t := by
  have q := (check (Nat.mod_lt t (by decide)) (h.evolves t)).1
  simpa only [sample,out,Nat.mod_mod] using q

theorem Safe.cycle (h : Safe x b) (n : Nat) :
    Safe (run x (11*n)) b := by
  refine ⟨h.1.returning n,?_⟩
  simpa only [show 11*n%11=0 by omega] using h.evolves (11*n)

theorem Safe.result (h : Safe x b) :
    x 2=b ∧ x 3=true ∧ x 4=true := by
  have q := check (by decide : 0<11) h.2
  exact ⟨q.1.trans (by cases b <;> decide),q.2.1 rfl⟩

theorem high (h : Ready x) (a : x 2=true) (d : x 3=true) (e : x 4=true) :
    Safe x true := by
  have u : ∀j : Fin 256,j.val.testBit 0=false → j.val.testBit 1=true →
      j.val.testBit 2=true → j.val.testBit 3=true → j.val.testBit 4=true →
      j.val ∈ field true 0 := by decide +kernel
  refine ⟨h,u ⟨word x 0 8,short ..⟩ ?_ ?_ ?_ ?_ ?_⟩
  all_goals rw [Center.word_bit _ _ (by decide)]
  · exact h.2.2.1
  · exact h.2.2.2
  · exact a
  · exact d
  exact e

theorem Safe.write (h : Safe x b) (n : Nat) :
    Safe (set (run x (11*n)) true) true := by
  have g := h.cycle n
  exact high (g.1.set true) rfl g.result.2.1 g.result.2.2

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Hold
