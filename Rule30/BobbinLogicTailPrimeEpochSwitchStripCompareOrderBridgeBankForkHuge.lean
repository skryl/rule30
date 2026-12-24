import Rule30.CouplerStripeBankWindowErase

/-! Add one high at 122 without disturbing either operation at 118.
The larger downstream claim has a separate finite certificate. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
open Carrier (Agree ray)
open Rule30.WriteChain.Bank

def huge (q r : Bool) : Row := fun j => if j=122 then true else Window.pins q r j

structure Certificate (x y : Row) (t j p : Nat) : Prop where
  same : Agree (↑j-1) (ray x t) (ray y t)
  cycle : Agree (↑j-1) (ray x (t+p)) (ray x t)
  low : ray x t j=true
  high : ray y t j=false
  change : ray x (t+p) j=false
  back : ray x (t+p+p) j=true

def certificate := Certificate (huge false false) (huge false true) 310000 214124 16

theorem through (q r : Bool) : Agree 121 (huge q r) (Window.pins q r) := by
  intro j l
  rw [huge,if_neg (by omega)]

theorem pins (q r : Bool) :
    huge q r 30=q ∧ huge q r 118=r ∧ huge q r 122=true := by
  exact ⟨(through q r _ (by decide)).trans (Window.literalPins q r).1,
    (through q r _ (by decide)).trans (Window.literalPins q r).2.1,by rw [huge,if_pos rfl]⟩

theorem fixed (q r a b : Bool) (j : Int) (u : j≠30) (v : j≠118) :
    huge q r j=huge a b j := by
  rw [huge,huge,Window.free q r a b j u v]

theorem first (q r : Bool) : ray (huge q r) 45 118=(q && !r) :=
  ((through q r).after _ _ (by decide)).trans (Window.at45 _ _)

theorem precise (q : Bool) (u : Nat) :
    ray (huge q false) u 118≠ray (huge q true) u 118 ↔ u≤44 ∨ q=true := by
  rw [(through q false).after _ _ (by decide),(through q true).after _ _ (by decide)]
  exact Window.precise _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
