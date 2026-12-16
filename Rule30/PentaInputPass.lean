import Rule30.PentaInputGuard

/-! The arrival and entire clock prefix survive eastern edits.
The margin increases by ten sites per 68-tick crossing. -/
namespace Rule30.Penta.Slant.Difference.Input
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
set_option Elab.async false
variable {f : Film} {c j : Int} {m t : Nat}

theorem Free.travel (g : Free f c) (p : j+31≤c) (h : Hot (f 0) j (track m)) :
    Hot (f (68*m)) (j-78*↑m) [middle] := by
  induction m generalizing f j c with
  | zero => rw [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero];exact h
  | succ m ih =>
    have u := ih (g.shifted 68) (by omega) (g.next p h)
    rw [shift,show 68+68*m=68*(m+1) by omega,show j-78-78*↑m=j-78*↑(m+1) by omega] at u
    exact u

theorem Free.untouched (g : Free f c) (p : j+31≤c) (h : Hot (f 0) j (track m))
    (l : t<68*m) : f t (j-10*↑m+5-↑t)=lane false t (-10*↑m+5-↑t) := by
  induction m generalizing f j c t with
  | zero => omega
  | succ m ih =>
    by_cases a : t<68
    · obtain ⟨d,w⟩ := g.strip p h (Nat.le_of_lt a)
      by_cases u : 73<10*m+t
      · rw [under d (by omega) (by omega),lane,lane,
          show (j-10*↑(m+1)+5-↑t-(j-78))%26=(-10*↑(m+1)+5-↑t)%26 by omega]
      let r := 73-10*m-t
      have b := Balance.common a w r (by unfold r;omega)
      have e := onBeat ⟨t,a⟩ ⟨m,by omega⟩ (by dsimp;omega)
      change (table middle t).low.testBit r=lane false t (↑r-78) at e
      rw [e,show j-78+↑r=j-10*↑(m+1)+5-↑t by unfold r;omega,
        show (↑r:Int)-78= -10*↑(m+1)+5-↑t by unfold r;omega] at b
      exact b
    have b := ih (t:=t-68) (g.shifted 68) (by omega) (g.next p h) (by omega)
    rw [shift,show 68+(t-68)=t by omega,
      show j-78-10*↑m+5-↑(t-68)=j-10*↑(m+1)+5-↑t by omega,
      lane,clock,show (t-68)%17=t%17 by omega,
      show (-10*↑m+5-↑(t-68):Int)%26=(-10*↑(m+1)+5-↑t)%26 by omega] at b
    exact b

end Rule30.Penta.Slant.Difference.Input
