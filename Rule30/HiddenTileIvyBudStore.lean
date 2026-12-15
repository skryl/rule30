import Rule30.HiddenTileIvyBudReset

/-! A hidden cell on an otherwise common twelve-cell word.
The invisible bit can be held, individually changed in a
diagnostic copy, or returned to the next ordinary packet. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Two.Feedback Two.Feedback.Control
open Recurrent (frame frame_add)
open Willow (Slot encode pair)

def spin := [10404,140453,140453]
def wake := [2721,140453,140453]
def code (b : Bool) := if b then 3150 else 2126
def Dormant (x y : Row) (b : Bool) := Stored x y 12 (code b)
def loadPath (b : Bool) : Dense.Steps :=
  if b then [(15,"33331"),(18,"33133"),(19,"31333")]
  else [(14,"33133"),(17,"13333"),(19,"33331")]
def spinPath (b : Bool) : Dense.Steps :=
  if b then [(10,"13333"),(14,"33313"),(13,"33331")]
  else [(14,"33313"),(15,"13333"),(16,"33331")]
def wakePath (b : Bool) : Dense.Steps :=
  if b then [(12,"13333"),(12,"33331"),(11,"33331")]
  else [(14,"33313"),(16,"13333"),(16,"33331")]

variable {x y : Row} {b : Bool}

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000

theorem spin.safe : spin.all Dense.safe=true := by decide +kernel
theorem wake.safe : wake.all Dense.safe=true := by decide +kernel

theorem startCheck (b : Bool) :
    check 12 (code b) spin (loadPath b) 14 (reset b)=true := by decide +revert +kernel

theorem spinCheck (b : Bool) :
    check 12 (code b) spin (spinPath b) 12 (code b)=true := by decide +revert +kernel

theorem wakeCheck (b : Bool) :
    check 8 (Five.packet (encode (Willow.pair b b))) wake (wakePath b) 12 (code b)=true := by
  decide +revert +kernel

theorem Residue.capture (g : Residue x (Dense.load spin y) b) : Dormant (frame x 3) y b :=
  Stored.route spin.safe g (startCheck b)

theorem Dormant.keep (g : Dormant x (Dense.load spin y) b) : Dormant (frame x 3) y b :=
  Stored.route spin.safe g (spinCheck b)

theorem Dormant.read (g : Dormant x (Dense.load wake y) b) :
    Five.Held (frame x 3) y (encode (Willow.pair b b)) := by
  have h := Stored.route wake.safe g (wakeCheck b)
  exact ⟨h.base,h.word⟩

theorem Dormant.packet (g : Dormant x y b) : Five.Held x y (encode 0) :=
  Stored.packet g _ (by decide) ((by decide : ∀a : Bool,
    Packet.agree 8 (code a) (Five.packet (encode 0))=true) b)

theorem Dormant.hidden (g : Dormant x y b) : x 10=b := by
  have q := g.word 10 (by decide)
  rw [Int.zero_add] at q
  apply q.symm.trans
  cases b <;> decide

theorem Dormant.swap (g : Dormant x y b) : Dormant (Mast.flip x 10) y (!b) := by
  constructor
  · intro i l
    rw [Mast.flip,if_neg (by omega),g.base _ l]
  intro i l
  have e : code (!b)=code b ^^^ 2^10 := by cases b <;> decide
  rw [e,Nat.testBit_xor,Nat.testBit_two_pow,Mast.flip,←g.word i l]
  by_cases u : i=10
  · subst i;simp
  simp [u,show 10≠i by omega,show (↑i:Int)≠10 by omega]

theorem Dormant.unique {z : Row} {c : Bool} (g : Dormant x y b) (h : Dormant z y c)
    (j : Int) (l : j<12) : x j≠z j ↔ j=10 ∧ b≠c := by
  by_cases u : j<0
  · rw [g.base _ u,h.base _ u]
    simp [show j≠10 by omega]
  have a := g.word j.toNat (by omega)
  have d := h.word j.toNat (by omega)
  rw [show (0:Int)+↑j.toNat=j by omega] at a d
  rw [←a,←d,show j=10 ↔ j.toNat=10 by omega]
  exact (by decide : ∀p q,∀i : Fin 12,(code p).testBit i.val≠(code q).testBit i.val ↔
    i.val=10 ∧ p≠q) _ _ ⟨j.toNat,by omega⟩

end Rule30.HiddenTile.Ivy.Bud
