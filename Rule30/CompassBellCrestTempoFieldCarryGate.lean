import Rule30.CompassBellCrestTempoFieldCarry

/-! A fixed menu of 16 truth tables. Neither the old register nor
the computation result occurs in a mask selection. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
open Rule30.HiddenTile.Pace (roll)

abbrev Op := Fin 16

def test (g : Op) (a b : Bool) := g.val.testBit (2*a.toNat+b.toNat)

def masks : List (Nat × Nat) :=
  [(118,80),(512,112),(848,414),(174,1028),
   (82,484),(458,1040),(594,644),(112,1156),
   (38,1422),(342,254),(452,1336),(216,286),
   (582,316),(206,104),(402,172),(282,146)]

def mask (g : Op) (b : Bool) :=
  let r := masks[g.val]'g.isLt
  if b then r.2 else r.1

def strip (g : Op) (a b : Bool) := 2^11*image a b+mask g b
def delay (a : Bool) := if a then 1 else 3
def toggle (v i : Nat) (e : Bool) := if e then v ^^^ 2^i else v
def front (g : Op) (a b e : Bool) :=
  roll (Duo.body (toggle (strip g a b) 48 e)) (delay a)
def merge (g : Op) (a b e f : Bool) :=
  roll (toggle (front g a b e) 53 f) (8-delay a)
def result (g : Op) (a b e f : Bool) := Duo.series 70 (merge g a b e f)

theorem short (g : Op) (b : Bool) : mask g b<2^11 := by
  have z : ∀g b,mask g b<2^11 := by decide +kernel
  exact z _ _

def Correct (g : Op) (a b e f : Bool) :=
  (front g a b e).testBit 53=b ∧
  (result g a b e f).testBit 0=false ∧
  (result g a b e f).testBit 1=test g (a ^^ e) (b ^^ f)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 6000 in
theorem verified (g : Op) (a b e f : Bool) : Correct g a b e f := by
  have z : ∀g a b e f,Correct g a b e f := by unfold Correct;decide +kernel
  exact z g a b e f

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry
