import Rule30.TrackChimeFrostFlightStencilDecode

/-! The whole next stencil lies inside the ordinary future
light cone of every site of the current one. The absolute times
and lab positions are specified, without editing the binary run. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

def cone (t : Nat) (a : Int) (u : Nat) (b : Int) :=
  t<u ∧ a-↑(u-t:Nat)≤b ∧ b≤a+↑(u-t:Nat)

theorem sweep (i n : Nat) :
    n+4*unitAt i≤date i n ∧ date i n<n+8*unitAt i ∧
    (15:Int)+↑n≤site i n ∧ site i n<15+↑(date i n) := by
  have a := timed i
  have z := scale i
  unfold site date
  omega

theorem west (i : Nat) : offset (i+1)+3≤offset i := by
  let a := 3*i+1
  have s : singleton.tap (a+1)<singleton.tap a := singleton.decrease a
  have t : singleton.tap (a+2)<singleton.tap (a+1) := singleton.decrease (a+1)
  have v : singleton.tap (a+3)<singleton.tap (a+2) := singleton.decrease (a+2)
  rw [offset,offset,show 3*(i+1)+1=a+3 by unfold a;omega]
  change _≤singleton.tap a
  omega

theorem reachable (i n m : Nat) (e : n≤m) (x y : Nat) (l : x≤2) (r : y≤2) :
    cone (date i n) (site i n+↑x) (date (i+1) m) (site (i+1) m+↑y) := by
  have a := sweep i n
  have b := sweep (i+1) m
  have c := scale i
  have d := scale (i+1)
  have v := west i
  have k := stretched i
  have z : 0<unitAt i := Nat.two_pow_pos _
  unfold cone site
  omega

theorem prepared (i n m : Nat) (e : n≤m) :
    cone (date i n+1) (site i n+1) (date (i+1) m) (site (i+1) m) := by
  have a := sweep i n
  have b := sweep (i+1) m
  have c := scale i
  have d := scale (i+1)
  have v := west i
  have k := stretched i
  have z : 0<unitAt i := Nat.two_pow_pos _
  unfold cone site
  omega

theorem separate (i n m : Nat) (e : n<m) :
    date i n<date i m ∧ site i n<site i m := by
  unfold site date
  omega

end Rule30.TrackChime.Frost.Flight.Stencil
