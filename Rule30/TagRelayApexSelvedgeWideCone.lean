import Rule30.TagRelayApexSelvedgeWide

/-! A suffix of the full encoder suffices to replay the sensor until
2,420 ticks after the permanent return to the background. -/
namespace Rule30.TagRelay.Apex.Selvedge.Wide
open HiddenTile.Holly.Home.Sixteen (Nibble place)
set_option Elab.async false

def ending (c : Nat) (y : Row) := route reader (1292+7*c) (supply (carry c y))

def segment (r : Nat) (cs : List Command) (i : Nibble) (y : Row) :=
  place (Sequence.lay cs (ending (adjust r cs) y)) i

def lower : Row := fun j => if j< -3967 then false else Fixed.lower j

variable {x y : Row} {cs : List Command} {r : Nat}

theorem endingSame {j : Int} (c : Nat) (l : j<0)
    (h : ∀k : Int,j+↑(offset c)-1≤k → k<0 → x k=y k) :
    ending c x j=ending c y j := by
  apply route_same reader (1292+7*c) l
  intro t a b
  apply home.cut b
  intro u z q
  apply carry_same c q
  intro k v s
  have e : reader.width=1661 := rfl
  exact h k (by unfold offset;omega) s

theorem suffix (r : Nat) (cs : List Command) (i : Nibble) (j : Int)
    (l : -3966-↑(landing r cs)≤j) :
    segment r cs i lower j=board r cs i j := by
  unfold segment board place supplyRow
  split
  · rename_i h
    apply Sequence.same cs h
    intro t a b
    apply endingSame (adjust r cs) b
    intro k z _
    exact if_neg (by unfold landing at l;omega)
  rfl

theorem cone (r : Nat) (cs : List Command) (i : Nibble) (t : Nat) (j : Int)
    (l : -3966-↑(landing r cs)≤j-↑t) :
    run (segment r cs i lower) t j=run (board r cs i) t j := by
  apply light_cone
  exact fun k h _ => suffix _ _ _ _ (by omega)

theorem column (r : Nat) (cs : List Command) (i : Nibble) (t : Nat)
    (l : t≤endTime r cs+2420) :
    run (segment r cs i lower) t sensor=run (board r cs i) t sensor :=
  cone _ _ _ _ _ (by unfold endTime sensor at *;omega)

end Rule30.TagRelay.Apex.Selvedge.Wide
