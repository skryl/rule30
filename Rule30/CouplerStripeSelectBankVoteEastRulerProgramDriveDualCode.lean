import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveBoard

/-! A distinct 26-site board. Two independent accumulators c,d
are stored literally at offsets 1,0, with d complemented.
An update of c controls d and a further western operand. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Store where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def encode (r : Store) : Nat :=
  0x3bcfcc0+32*r.a.toNat+16*(!r.b).toNat+8*(r.a && r.b).toNat+
    4*(r.a && !r.b).toNat+2*r.c.toNat+(!r.d).toNat

def gate (r : Store) := r.c ^^ (!r.a && !r.b)

def next (r : Store) : Store :=
  ⟨!r.a,r.b ^^ r.a,gate r,r.d ^^ !gate r⟩

def index (r : Store) := r.a.toNat+2*(!r.b).toNat

theorem layout (r : Store) :
    let u := encode r
    u<2^26 ∧ u.testBit 25=true ∧ u.testBit 5=r.a ∧ u.testBit 4=(!r.b) ∧
    u.testBit 1=r.c ∧ u.testBit 0=(!r.d) := by
  cases r
  decide +revert +kernel

theorem step (r : Store) : walk (encode r) 128=encode (next r) := by
  cases r
  decide +revert +kernel

theorem sample (r : Store) :
    let z := walk (encode r) 51
    z.testBit 1=(!gate r) ∧ z.testBit 0=(next r).d := by
  cases r
  decide +revert +kernel

theorem allValid (r : Store) (i : Fin 19) : valid 17 (encode r) i.val=true := by
  cases r
  decide +revert +kernel

theorem trace (r : Store) :
    let p := stages 17 (encode r)
    (p 12).2=18 ∧ (p 12).1.testBit 5=r.a ∧
    (p 13).2=20 ∧ (p 13).1.testBit 4=r.b ∧
    (p 16).1.testBit 1=r.c ∧ (p 17).2=24+index r ∧
    (p 17).1.testBit 0=r.d ∧ (p 17).1.testBit 1=(!gate r) ∧
    (p 18).1.testBit 0=(!(r.d ^^ (!gate r && (r.a || !r.b)))) ∧
    (p 19).2<51 := by
  cases r
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Dual
