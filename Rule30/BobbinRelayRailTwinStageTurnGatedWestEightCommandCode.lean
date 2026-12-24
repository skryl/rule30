import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandBackground

/-!
Ten eight-tick instructions with a common interface to the permanent controller.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Op where
  m : Fin 5
  u : Bool
  deriving DecidableEq

def state : Nat → Nat
  | 0 => 170
  | 1 => 171
  | 2 => 172
  | 3 => 184
  | 4 => 213
  | _ => 52

def key : Nat → Nat
  | 0 => 0x0
  | 1 => 0x1000100010000000100010001000000010001000100000001000100010000000
  | 2 => 0x1900198019000980190019801900098019001980190009801900198019000980
  | 3 => 0xf57bf57bf57f777ef57bf57bf57f777ef57bf57bf57f777ef57ff57bf57f757f
  | 4 => 0x204020402040200020402040204020002040204020402000204020402040200
  | _ => 0

/-- Low bit first. Complementing u changes just the low result. -/
def call (c : Op) (v : Nat) := (key c.m).testBit (v%256) ^^ c.u

def tape : Nat → Bool → Nat
  | 0, false => 0x0210c80a40bb0bc0bd
  | 0, true => 0x1331df1b01a01a41a5
  | 1, false => 0x01f0e308d090095094
  | 1, true => 0x10d1ec19a180185184
  | 2, false => 0x0d407803802c02b02a
  | 2, true => 0x19212b162177170171
  | 3, false => 0x09f02c06107807f07e
  | 3, true => 0x15b1d21b91ac1ab1aa
  | 4, false => 0x03b0d20b90ac0ab0aa
  | 4, true => 0x12f1c21a11b81bf1be
  | _, _ => 0

def patch (c : Op) (next : Fin 6) :=
  512*state c.m + ((tape c.m c.u >>> (12*next.val))%512)

def token (c : Op) := 2*state c.m + c.u.toNat

def transfer (c : Op) (w : Nat) := evolve (join 1 9 (token c) w) 8

def tag : List Op → Fin 6
  | [] => 5
  | c::_ => c.m.castSucc

def Fits (p : Nat → Bool) (s : Fin 6) :=
  ∀i : Nat,i<8 → p i=(state s).testBit (7-i)

theorem finish : Fits west 5 := by
  have q : ∀i : Fin 8,west i.val=(state 5).testBit (7-i.val) := by decide +kernel
  intro i a
  exact q ⟨i,a⟩

theorem pieces : ∀m : Fin 5,∀u : Bool,∀n : Fin 6,
    let w := patch ⟨m,u⟩ n
    w/256=token ⟨m,u⟩ ∧ w/512=state m := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
