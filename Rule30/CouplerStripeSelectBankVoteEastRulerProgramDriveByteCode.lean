import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveLoop

/-! Eight independently specified choices of two noncommuting
instructions. There are only 36 cyclic classes. A class and starting
phase determine the entire controller, with separate data bits. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Byte
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

abbrev Program := Fin 256

def stock : Nat → Nat
  | 0 => 0x40
  | 1 => 0x9fdb447fad0bd8ce5702155b24728ed57e7ee50f1c959ddc
  | 3 => 0x256c29f5693eef9253510f545f374d53e1b0d42c28714a99e32df2e527959431a30ab4ce
  | 5 => 0xe8200ae716319fd8e6dfa4accd5d43f041d874121f022b108f2cb77b231
  | 7 => 0x27284c52b4f15b087e7216f001d4577
  | 9 => 0x46eb8e3443e5e99bb48364772d478db223c13107b68c3d5ff67b
  | 11 => 0x4b1eb54bb1ac1408abe3c7a6c40b3c628570811ed461c3f1c
  | 13 => 0x9ee6a3f2a934931ed58005014739b9fd76951310e14c39e86bfca2b10f02d2e7d
  | 15 => 0x43aea676e0a31b2d87659f77
  | 17 => 0x21191
  | 19 => 0x7cd35af4398b3fcd08d7958c5b93279f03d850465418a761567284302ff4afa94a7a53f74c235ea43d7053a3d301de4d
  | 21 => 0x747ff19e9f6b0f6eb6c50827a221ae797d0d18bc7d47f8b8f9587
  | 23 => 0x3e2cba9cf66bf6786bfed1acae92d9071
  | 25 => 0x1e4c5ea55008a780ecec90c26d61bea8016f8acbe2eed5660608cf0ac0a29
  | 27 => 0x944eed85c909a30c4dfc9a7a3e0f396721328ed7176871
  | 29 => 0x74dcda569610c6ab75b1fc139ba29475d3feab8736ebfcf5781e76a1592c9ea618e3a
  | 31 => 0xf8b25808840872dc50ed931a9c226a30d987ed3c264b8dbd0df13ed9df11d72771222fc78a635abfb6af0d
  | 37 => 0xe9bcdff30d6f729cc7
  | 39 => 0x1d04170d2cfc0ed04a786226672b97bced90fa5d4fcbb73837bf6d1f1be8
  | 43 => 0x2389f57bc46d1f650942c43a0e007760a529cc97d
  | 45 => 0x3e2c960221293d47ae41ec283f1392c6445492798820b60d
  | 47 => 0x7cd358459c3060db0ca965f3028f68f6275c38fffa2b
  | 51 => 0x7cd358459c3
  | 53 => 0xfb8639e493f074bc5ce52bc
  | 55 => 0xfac5d1f87bccc13776b2337bd7a461a3b6e8eed8470ba611654b2ea51dad399282b8edbcea683d1d2fe
  | 59 => 0x741006ffce2a7ba5568bd55c0bb00443b019ee1
  | 61 => 0x253e09d66fac8e10c4addb3f0f3b0fea52db6aef93e93d9777be14054f9911942639c3efb420217ac0fe9f82b8163ff1
  | 63 => 0x9743359ca4c48df1
  | 85 => 0x7cf
  | 87 => 0xe75ec1b4d1f1f99e7cf224bc5d08b277949aed18d3a60
  | 91 => 0x2374a9622a0503a003454f651fa997d7c70d16330238633d380942f681
  | 95 => 0x12d0587563feaf7deddc4b54226b259c9b775837c8d7120bc212fc1818daed0792d4544ae21b97228e84dacf38f6c64cdf8db7afe2cd7d
  | 111 => 0x10bf67f1b99d77b59bde0e98eb17004967017d8638cc8e223da0ccf5862ad
  | 119 => 0x1f34c1b02a0ce
  | 127 => 0x8fdf49d5e7eb218897c678df2fc509dc4bd39
  | 255 => 0xe7
  | _ => 0

def rotate (p i : Nat) := ((p >>> i) ||| (p <<< (8-i))) % 256

def representative (p : Program) := (List.range 8).foldl
  (fun n i => min n (rotate p.val i)) p.val

def phase (p : Program) := ((List.range 8).find?
  (fun i => rotate (representative p) i==p.val)).getD 0

def code (p : Program) : Program := ⟨representative p%256,Nat.mod_lt _ (by decide)⟩

theorem choice (p : Program) :
    stock (code p).val≠0 ∧ phase p<8 ∧
    ∀i : Fin 8,(code p).val.testBit ((phase p+i.val)%8)=p.val.testBit i.val := by
  decide +revert +kernel

def action (b : Bool) : Loop.Op := ⟨!b,b,true⟩

theorem order (f g : Bool) :
    let a := (action false).act f g
    let b := (action true).act f g
    ((action true).act a.1 a.2).2≠((action false).act b.1 b.2).2 := by
  decide +revert +kernel

def head (q : Program) (k : Nat) := walk (stock q.val) (16*(k%8))

def frame (q : Program) (k : Nat) (f g : Bool) :=
  head q k * 4 + 2*f.toNat + g.toNat

def test (q : Program) (k : Nat) (f g : Bool) :=
  let d := (action (q.val.testBit k)).act f g
  walk (frame q k f g) 16 == frame q (k+1) d.1 d.2

theorem verified (q : Program) : stock q.val≠0 →
    ∀k : Fin 8,head q k.val<2^437 ∧ ∀f g : Bool,test q k.val f g=true := by
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Byte
