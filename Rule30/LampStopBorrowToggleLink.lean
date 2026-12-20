import Rule30.LampStopBorrowToggle

/-! A pair of different pressures takes the same physical western
input to two different next states, keeping all later data common. -/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)

def Link (a b c d : Word) :=
  ∀ (x y : Row), Strip x (-23) 24 c.bits → Strip y (-23) 24 d.bits →
  (∀i : Int, i< -23 → x i=y i) →
  ∀i : Int, i< -23 → plant a x i=plant b y i

end Rule30.LampStop.Borrow.Toggle
