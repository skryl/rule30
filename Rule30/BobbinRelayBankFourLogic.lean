import Rule30.BobbinRelayBankFourBoard

/-!
All sixty-four maps (x,y) ↦ (f x,g x y) fit the same four-state
interface. Each lower register can ingest an arbitrary binary Boolean
gate of two generated bits and compute any unary update of the first.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Logic
set_option Elab.async false

abbrev Code := Fin 64

def eval (c : Code) (s : State) : State :=
  (c.val.testBit (4+s.1.toNat),c.val.testBit (2*s.1.toNat+s.2.toNat))

def index (f : Bool → Bool) (g : Bool → Bool → Bool) : Code :=
  let a := (g false false).toNat
  let b := (g false true).toNat
  let c := (g true false).toNat
  let d := (g true true).toNat
  let u := (f false).toNat
  let v := (f true).toNat
  ⟨(a+2*b+4*c+8*d+16*u+32*v)%64,Nat.mod_lt _ (by decide)⟩

theorem complete (f : Bool → Bool) (g : Bool → Bool → Bool) (s : State) :
    eval (index f g) s = (f s.1,g s.1 s.2) := by
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> simp only [index,eval] <;>
    generalize g false false = a <;> generalize g false true = b <;>
    generalize g true false = c <;> generalize g true true = d <;>
    generalize f false = u <;> generalize f true = v <;> decide +revert +kernel

def width (c : Code) : Nat :=
  if c.val = 22 ∨ c.val = 25 ∨ c.val = 38 ∨ c.val = 41 then 43 else 46

/-- Least significant bit at the lower address. Bits 0..3 of an
opcode give the responses of g at 00,01,10,11 in order. Bits 4 and 5
give the two responses of f. -/
def records : List Nat := [
    0x183983060c26,0x0c030600334c,0x19ad60000000,0x1fbb3060c1a6,
    0x0cce0cc0334c,0x08a8ec000000,0x0cd15edf7bd3,0x3ef8fbb33098,
    0x0cc1ccc0334c,0x0cd153000000,0x08a81fdd3dac,0x3ef8fbb06613,
    0x3f7398306613,0x0fd980000613,0x03e660030613,0x187019830613,
    0x3e3b998060c0,0x1fbb300000c0,0x186cc18060c0,0x186c183060c0,
    0x39f660c000c0,0x0c0000000000,0x018000000000,0x0cfd99fb00c0,
    0x3b98300000c0,0x003000000000,0x018000000000,0x0cfd9986ecc0,
    0x3b6ccc0300c0,0x183983000000,0x19c183000000,0x0cfd99836e18,
    0x3e6d998060c0,0x0ff060c000c0,0x19ce60c000c0,0x0ce01987ccc0,
    0x3eecc18060c0,0x0c0300c00600,0x018060180600,0x3ecc18000000,
    0x3b7ccc0060c0,0x0180601800c0,0x0c0300c03000,0x3ef833000000,
    0x18660c030600,0x0c03060000c0,0x018060c000c0,0x0cfdf7770cc0,
    0x187019830612,0x1e73eb000012,0x0ff067ec19a7,0x1e1418000001,
    0x3b9bf660cd31,0x08a81fdd3dad,0x0c00601937cd,0x0810f3000001,
    0x3ef8fbb33099,0x0cd0527ba747,0x0c00600326f8,0x0c8f23000001,
    0x0dfb33e66612,0x0c187bd30001,0x0c030607e9e7,0x0cfd98300cd2
  ]

def record (c : Code) := records[c.val]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem valid (c : Code) (s : State) :
    sweep (record c) (width c) (incoming s) = incoming (eval c s) ∧
    sweep (record c) (width c) idle = incoming (eval c (false,false)) := by
  rcases s with ⟨x,y⟩
  decide +revert +kernel

def tile (c : Code) : Tile :=
  ⟨width c,record c,eval c,(false,false),by unfold width;split <;> decide,valid c⟩

def assemble (f : Nat → Bool → Bool) (g : Nat → Bool → Bool → Bool) : Deck :=
  fun i => tile (index (f i) (g i))

theorem step (f : Nat → Bool → Bool) (g : Nat → Bool → Bool → Bool) (i d : Nat) :
    let w := assemble f g
    let s := Deck.scan w (i+1) d
    Deck.scan w i (d+1) = (f i s.1,g i s.1 s.2) := by
  dsimp only
  rw [Deck.advance _ _ _ rfl]
  exact complete _ _ _

/-- Both arguments of each gate can be read from the following
register on this very orbit at the same instant. -/
theorem gates (f : Nat → Bool → Bool) (g : Nat → Bool → Bool → Bool)
    {i n N : Nat} (lt : i < n) (len : n < N) :
    let w := assemble f g
    let x := Deck.program w N
    let s := Deck.read x w (i+1) n
    Deck.read x w i n = (f i s.1,g i s.1 s.2) := by
  dsimp only
  rw [Deck.finite _ (Nat.le_of_lt lt) len,Deck.finite _ lt len,Deck.answer,Deck.answer,
    show n+1-i=n+1-(i+1)+1 by omega]
  exact step _ _ _ _

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Logic
