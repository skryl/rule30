import Rule30.QuickLibraryRankPlan

/-!
Check the four observed cells against the full incoming signal. The
last two equations test single-cell dependence in separate evolutions.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier Packet Rule30.Plan.Packed

def frame (d : Distance) (q b : Bool) (u : Nat) :=
  join 1 4 u (longWord q b >>> (17-d.val))

abbrev Quad := Bits × Bool

def grab (z t : Nat) : Quad :=
  let p := Packet.evolve z t
  ((p.testBit 3,p.testBit 2,p.testBit 1),p.testBit 0)

/-- For address a, change only the selected cell at date s. -/
def tweak (z s t : Nat) (a : Bool) :=
  let n := if a then 1 else 2
  (Packet.evolve ((Packet.evolve z s) ^^^ (1 <<< n)) (t-s)).testBit 0

def Work (d : Distance) (p : Plan) (z : Nat) : Prop :=
  let x := (grab z p.loadAt).1
  let y := grab z p.writeAt
  let v := (grab z p.addAt).2
  x.1=(z.testBit 3 ^^ nominal d) ∧
  y.1=Seal.flip x ∧
  v=(y.2 ^^ Seal.choose x.1 y.1 ^^ p.sign) ∧
  tweak z p.writeAt p.addAt x.1=(!v) ∧
  tweak z p.writeAt p.addAt (!x.1)=v

def Next (p : Plan) (z : Nat) (g k : Bool) : Prop :=
  let x := (grab z p.loadAt).1
  let f := p.recall x.1 g k
  let old := previous x g k
  let v := (grab z f.add).2
  Seal.choose (!x.1) (grab z f.see).1=old ∧
  v=((grab z p.addAt).2 ^^ old ^^ f.sign) ∧
  tweak z f.see f.add (!x.1)=(!v) ∧
  Seal.choose (!x.1) (grab z f.pairAt).1=old ∧
  Seal.choose x.1 (grab z f.pairAt).1=Seal.choose x.1 (grab z p.writeAt).1 ∧
  ((grab z f.pairAt).1.1 || (Packet.evolve z f.pairAt).testBit 4)=true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem work (d : Distance) (q b : Bool) (u : Fin 16) :
    Work d (plan d q b) (frame d q b u.val) := by
  dsimp only [Work]
  cases q <;> cases b <;> decide +revert +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem next (d : Distance) (q b : Bool) (u : Fin 16) (g k : Bool) :
    Next (plan d q b) (frame d q b u.val) g k := by
  dsimp only [Next]
  cases q <;> cases b <;> cases g <;> decide +revert +kernel

end Rule30.Quick.Seven.Library.Rank
