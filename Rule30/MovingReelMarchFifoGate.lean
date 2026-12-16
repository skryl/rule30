import Rule30.MovingReelMarchFifoCode

/-!
All binary Boolean functions update the same two-place queue.
The instruction is fixed by the truth table alone. Proof witnesses
give intermediate words and cuts and do not enter the initial row.
-/
namespace Rule30.MovingReel.March.Fifo
open Drive (Command Program)
open Cache (At keep)

abbrev Gate := Bool → Bool → Bool

def emit (f : Gate) : Command :=
  match f false false,f false true,f true false,f true true with
  | false,false,false,false => ⟨0x2982015,0x1868,0x671fc2⟩
  | true,false,false,false => ⟨0x3c80150,0xc86,0x7fe0e⟩
  | false,true,false,false => ⟨0xc75416,0x1e5a,0x3380388⟩
  | true,true,false,false => ⟨0x308c09b,0x1959,0xe73e60⟩
  | false,false,true,false => ⟨0x11c4150,0xc86,0xc33e0e⟩
  | true,false,true,false => ⟨0x2fa2015,0x1868,0x11fc2⟩
  | false,true,true,false => ⟨0x313e103,0x839,0x8818f8⟩
  | true,true,true,false => ⟨0x31dd55c,0x83f,0x800083⟩
  | false,false,false,true => ⟨0x37d016,0x860,0x3c00f80⟩
  | true,false,false,true => ⟨0x2283065,0x1802,0x7cf00⟩
  | false,true,false,true => ⟨0x1b1a015,0x1868,0x24c1fc2⟩
  | true,true,false,true => ⟨0x357910a,0xc86,0x8860f0⟩
  | false,false,true,true => ⟨0x28511d7,0x825,0xc20⟩
  | true,false,true,true => ⟨0xdb070,0xd0b,0x3f04c0f⟩
  | false,true,true,true => ⟨0x3276045,0x1e5f,0x909038⟩
  | true,true,true,true => ⟨0x3b2015,0x1868,0x3841fc2⟩

structure Witness where
  second : Nat
  third : Nat
  fourth : Nat
  cut2 : Nat
  cut3 : Nat
  cut4 : Nat
  cut5 : Nat

def witness (f : Gate) (a b : Bool) : Witness :=
  match f false false,f false true,f true false,f true true,a,b with
  | false,false,false,false,false,false => ⟨0x8e6027,0x1d78f7,0xef98f7,0x651ca,0x2ad524,0x234c13f,0x2d6cd0a⟩
  | false,false,false,false,false,true => ⟨0x6eb027,0x4978f7,0xbd98f7,0x2bed290,0x366026b,0x26e191d,0x755418⟩
  | false,false,false,false,true,false => ⟨0xe6027,0x1d78f7,0xef98f7,0x54efd0,0x106d4db,0x234c13f,0x2d6cd0a⟩
  | false,false,false,false,true,true => ⟨0x2cb027,0xf978f7,0xbd98f7,0x64abc,0x2c22a0d,0x26e1956,0x755418⟩
  | true,false,false,false,false,false => ⟨0x45667d,0xa68f7,0x4f98f7,0x20451ca,0x385c03f,0xbe09d3,0x16d07c5⟩
  | true,false,false,false,false,true => ⟨0x81367d,0x30b8f7,0xbd98f7,0x15ed290,0x3000bff,0x222ef91,0x755418⟩
  | true,false,false,false,true,false => ⟨0x4be67d,0xe268f7,0xef98f7,0x546fd0,0x8be7c1,0x2f45242,0x2d6cd0a⟩
  | true,false,false,false,true,true => ⟨0x27367d,0x30b8f7,0xbd98f7,0x3a0499f,0x1e3c02d,0x222ef91,0x755418⟩
  | false,true,false,false,false,false => ⟨0x5fe0db,0xff98f7,0xaf98f7,0x12251ca,0x3e4045f,0x16d0c5e,0x2d6cda0⟩
  | false,true,false,false,false,true => ⟨0xda30db,0xbd98f7,0xf7d8f7,0x316d290,0x2784d5a,0x755418,0x151ff08⟩
  | false,true,false,false,true,false => ⟨0x9560db,0x7f98f7,0xaf98f7,0x13201ff,0x3363827,0x12c6567,0x2d6cda0⟩
  | false,true,false,false,true,true => ⟨0x29f0db,0xa7d8f7,0xbd98f7,0x564abc,0xae0115,0x22bef10,0x755418⟩
  | true,true,false,false,false,false => ⟨0x1ba8f7,0xef98f7,0x4f98f7,0x30f839a,0x10e68e3,0x2d6cd0a,0x16d07c5⟩
  | true,true,false,false,false,true => ⟨0x3678f7,0xbd98f7,0xf7d8f7,0x32ed290,0x22beb21,0x755418,0x151ff08⟩
  | true,true,false,false,true,false => ⟨0xfc88f7,0x8f98f7,0xef98f7,0x1a0efd0,0x3311a97,0x147a24,0x2d6cd0a⟩
  | true,true,false,false,true,true => ⟨0x2998f7,0x27d8f7,0xbd98f7,0x200b2ff,0xc7e155,0x22be84d,0x755418⟩
  | false,false,true,false,false,false => ⟨0x456858,0xe468f7,0xef98f7,0x20451ca,0x204b735,0x2e144b2,0x2d6cd0a⟩
  | false,false,true,false,false,true => ⟨0x813858,0xabb8f7,0xbd98f7,0x15ed290,0x164aa3c,0x3acc980,0x755418⟩
  | false,false,true,false,true,false => ⟨0x4be858,0xe68f7,0x4f98f7,0x546fd0,0x4a5bcd,0xbe085f,0x16d07c5⟩
  | false,false,true,false,true,true => ⟨0x273858,0xabb8f7,0xbd98f7,0x3a0499f,0xf352d,0x3acc980,0x755418⟩
  | true,false,true,false,false,false => ⟨0x8e61a8,0xe68f7,0x4f98f7,0x651ca,0x2a25d24,0xbe085f,0x16d07c5⟩
  | true,false,true,false,false,true => ⟨0x6eb1a8,0x1fb8f7,0xbd98f7,0x2bed290,0x21566b,0x2226d9b,0x755418⟩
  | true,false,true,false,true,false => ⟨0xe61a8,0xe68f7,0x4f98f7,0x54efd0,0x4396db,0xbe085f,0x16d07c5⟩
  | true,false,true,false,true,true => ⟨0x2cb1a8,0x1fb8f7,0xbd98f7,0x64abc,0x84d20d,0x2226d9b,0x755418⟩
  | false,true,true,false,false,false => ⟨0x63a8f7,0x4f98f7,0xaf98f7,0x3cc51ca,0xb78f81,0x16d07c5,0x2d6cda0⟩
  | false,true,true,false,false,true => ⟨0xf678f7,0xbd98f7,0xf7d8f7,0x316d290,0x22269de,0x755418,0x151ff08⟩
  | false,true,true,false,true,false => ⟨0xb7a8f7,0xef98f7,0x4f98f7,0x2226fd0,0x2e144d8,0x2d6cd0a,0x16d07c5⟩
  | false,true,true,false,true,true => ⟨0x2998f7,0x27d8f7,0xbd98f7,0x31012ff,0xc7e155,0x22be84d,0x755418⟩
  | true,true,true,false,false,false => ⟨0xcea8f7,0xef98f7,0x4f98f7,0x2cc51ca,0x1e0d90f,0x2d6cd0a,0x16d07c5⟩
  | true,true,true,false,false,true => ⟨0x8078f7,0xbd98f7,0xf7d8f7,0x316d290,0x2226afc,0x755418,0x151ff08⟩
  | true,true,true,false,true,false => ⟨0xcca8f7,0xef98f7,0x4f98f7,0xa26fd0,0x1e0d90f,0x2d6cd0a,0x16d07c5⟩
  | true,true,true,false,true,true => ⟨0xc198f7,0x27d8f7,0xbd98f7,0x3b802b7,0xc51dae,0x22be84d,0x755418⟩
  | false,false,false,true,false,false => ⟨0x7befcd,0x7578f7,0xef98f7,0x32c51ca,0x294e60f,0xbab08b,0x2d6cd0a⟩
  | false,false,false,true,false,true => ⟨0x8a3fcd,0xf7d8f7,0x1598f7,0x176d290,0x2c4ce74,0x151ff08,0x23f006f⟩
  | false,false,false,true,true,false => ⟨0x4dcfcd,0x1d78f7,0xef98f7,0x1526fd0,0x25d475,0x234c13f,0x2d6cd0a⟩
  | false,false,false,true,true,true => ⟨0x97bfcd,0x598f7,0xf7d8f7,0x1994abc,0x12aee4c,0x23f006f,0x151ff08⟩
  | true,false,false,true,false,false => ⟨0xb12f77,0xaf98f7,0x4f98f7,0x32651ca,0x16d1b68,0x2d6cda0,0x16d07c5⟩
  | true,false,false,true,false,true => ⟨0xe57f77,0xa7d8f7,0xbd98f7,0x29ed290,0x13a8e52,0x22bef10,0x755418⟩
  | true,false,false,true,true,false => ⟨0x702f77,0x8f98f7,0xef98f7,0x20903ff,0x3310c9f,0x147a24,0x2d6cd0a⟩
  | true,false,false,true,true,true => ⟨0xabff77,0xbd98f7,0xf7d8f7,0x1364abc,0x3a66680,0x755418,0x151ff08⟩
  | false,true,false,true,false,false => ⟨0x8e660f,0x3718f7,0xef98f7,0x651ca,0x182c924,0x2e144e1,0x2d6cd0a⟩
  | false,true,false,true,false,true => ⟨0x6eb60f,0xbd98f7,0xf7d8f7,0x2bed290,0x222376b,0x755418,0x151ff08⟩
  | false,true,false,true,true,false => ⟨0xe660f,0x3718f7,0xef98f7,0x54efd0,0x241b49f,0x2e144e1,0x2d6cd0a⟩
  | false,true,false,true,true,true => ⟨0x2cb60f,0xbd98f7,0xf7d8f7,0x64abc,0x2799a0d,0x755418,0x151ff08⟩
  | true,true,false,true,false,false => ⟨0xa068f7,0xef98f7,0x4f98f7,0x20451ca,0x2e14750,0x2d6cd0a,0x16d07c5⟩
  | true,true,false,true,false,true => ⟨0x96b8f7,0xbd98f7,0xf7d8f7,0x15ed290,0x22be1ac,0x755418,0x151ff08⟩
  | true,true,false,true,true,false => ⟨0xea68f7,0x4f98f7,0xaf98f7,0x546fd0,0xbe09d3,0x16d07c5,0x2d6cda0⟩
  | true,true,false,true,true,true => ⟨0xceb8f7,0xbd98f7,0xf7d8f7,0xaf80b7,0x22be1a6,0x755418,0x151ff08⟩
  | false,false,true,true,false,false => ⟨0x592f98,0x7f98f7,0xaf98f7,0x34c51ca,0x30029ff,0x12c6567,0x2d6cda0⟩
  | false,false,true,true,false,true => ⟨0xf57f98,0xfa78f7,0xbd98f7,0x196d290,0xdce703,0x22be1c6,0x755418⟩
  | false,false,true,true,true,false => ⟨0x5d2f98,0xef98f7,0x4f98f7,0xa26fd0,0x3f019a3,0x2d6cd0a,0x16d07c5⟩
  | false,false,true,true,true,true => ⟨0xb39f98,0x1598f7,0xf7d8f7,0x32852b7,0x12d3a48,0x23f006f,0x151ff08⟩
  | true,false,true,true,false,false => ⟨0x76efa1,0xaf98f7,0x4f98f7,0x3451ca,0x13c00ff,0x2d6cda0,0x16d07c5⟩
  | true,false,true,true,false,true => ⟨0xe83fa1,0x88d8f7,0xbd98f7,0x3f24664,0xb847da,0x26e0ed4,0x755418⟩
  | true,false,true,true,true,false => ⟨0xf8efa1,0xaf98f7,0x4f98f7,0x2c6fd0,0x13c039f,0x2d6cda0,0x16d07c5⟩
  | true,false,true,true,true,true => ⟨0x987fa1,0xd98f7,0xf7d8f7,0x6b4abc,0x3d21734,0x23f006f,0x151ff08⟩
  | false,true,true,true,false,false => ⟨0xa3e8f7,0x8f98f7,0xef98f7,0x32251ca,0x1f058b0,0x147a24,0x2d6cd0a⟩
  | false,true,true,true,false,true => ⟨0xe238f7,0xbd98f7,0xf7d8f7,0x316d290,0x22be9c2,0x755418,0x151ff08⟩
  | false,true,true,true,true,false => ⟨0x7568f7,0xef98f7,0x4f98f7,0x7201ff,0x12ea88b,0x2d6cd0a,0x16d07c5⟩
  | false,true,true,true,true,true => ⟨0x9038f7,0xbd98f7,0xf7d8f7,0x30692b7,0x22be86c,0x755418,0x151ff08⟩
  | true,true,true,true,false,false => ⟨0x8e62a1,0xaf98f7,0x4f98f7,0x651ca,0x3885d24,0x2d6cda0,0x16d07c5⟩
  | true,true,true,true,false,true => ⟨0x6eb2a1,0x6d98f7,0xf7d8f7,0x2bed290,0x3a2d06b,0x23f005f,0x151ff08⟩
  | true,true,true,true,true,false => ⟨0xe62a1,0xaf98f7,0x4f98f7,0x54efd0,0x13c00ff,0x2d6cda0,0x16d07c5⟩
  | true,true,true,true,true,true => ⟨0x2cb2a1,0x6d98f7,0xf7d8f7,0x64abc,0x3a26e0d,0x23f005f,0x151ff08⟩

def Valid (f : Gate) (a b : Bool) :=
  let w := witness f a b
  Good (emit f) (front a b) w.second w.cut2 ∧
  w.second.testBit 12=b ∧
  Good keep w.second w.third w.cut3 ∧
  Good keep w.third w.fourth w.cut4 ∧
  Good keep w.fourth (pair b (f a b)) w.cut5

def table (u v w x : Bool) : Gate := fun a b=>
  if a then (if b then x else w) else (if b then v else u)

set_option maxRecDepth 7000
set_option maxHeartbeats 4800000

theorem block0 (w x a b : Bool) : Valid (table false false w x) a b := by
  cases w <;> cases x <;> cases a <;> cases b <;> unfold Valid Good <;> decide +kernel

theorem block1 (w x a b : Bool) : Valid (table false true w x) a b := by
  cases w <;> cases x <;> cases a <;> cases b <;> unfold Valid Good <;> decide +kernel

theorem block2 (w x a b : Bool) : Valid (table true false w x) a b := by
  cases w <;> cases x <;> cases a <;> cases b <;> unfold Valid Good <;> decide +kernel

theorem block3 (w x a b : Bool) : Valid (table true true w x) a b := by
  cases w <;> cases x <;> cases a <;> cases b <;> unfold Valid Good <;> decide +kernel

theorem certified (f : Gate) (a b : Bool) : Valid f a b := by
  rw [show f=table (f false false) (f false true) (f true false) (f true true) by
    funext x y;cases x <;> cases y <;> rfl]
  cases f false false <;> cases f false true
  · exact block0 ..
  · exact block1 ..
  · exact block2 ..
  · exact block3 ..

structure Frame (p : Program) (i : Nat) (f : Gate) : Prop where
  head : p i=some first
  tail : p (i+1)=some (emit f)
  k1 : p (i+2)=some keep
  k2 : p (i+3)=some keep
  k3 : p (i+4)=some keep

variable {p : Program} {z : Row} {a b : Bool} {i : Nat} {f : Gate}

theorem update (e : Frame p i f) (h : At p z i 24 (pair a b)) :
    run z (26*(i+1)) (position (i+1)+12)=a ∧
    run z (26*(i+2)) (position (i+2)+12)=b ∧
    At p z (i+5) 24 (pair b (f a b)) := by
  obtain ⟨s,pin,k,l,m⟩ := certified f a b
  have u := applyStep h e.head (firstOK a b)
  have v := applyStep u e.tail s
  have g := v.pin (by decide : 12<24)
  rw [show (↑(12:Nat):Int)=12 by decide,pin] at g
  exact ⟨(exposed u).2,g,applyStep (applyStep (applyStep v e.k1 k) e.k2 l) e.k3 m⟩

end Rule30.MovingReel.March.Fifo
