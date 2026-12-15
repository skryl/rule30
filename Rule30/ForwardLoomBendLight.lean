import Rule30.ForwardLoomBendAnchor

/-! The actual armed trajectory follows the expected phase at the
anchor up to the final read. A lower bound on the intact part is
needed even on the early ticks while the sender is still moving. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile Ruler

variable (n : Nat)

theorem lower {t : Nat} (h : t≤date n) (i : Int) (l : i-↑t<inlet n) :
    run (seed n false) t i=rest n t i := by
  have e := preserved n false h _ l
  rwa [frame,Int.sub_add_cancel,show i-↑t-inlet n=i+↑(date n)-↑t by have := here n;omega] at e

theorem carrier {t : Nat} (i : Int) (l : inlet n≤i-↑t) (w : i≤ -87) :
    run (seed n false) t i=rest n t i := by
  let k := t/68
  have hl : i-↑t<sender n-78*↑(k+1:Nat)+2 := by
    unfold k sender Phase.start
    unfold inlet sender Phase.start Phase.lip at l
    omega
  have h := (Phase.loaded (sender n) false).approach k (t:=t) (by unfold k;omega)
    (by unfold k;omega) (i-↑t) hl
  rw [← east n false t _ l,frame,Int.sub_add_cancel] at h
  have u := here n
  rw [h,rest,ground,if_neg (by omega),if_neg (by omega),lane,lane,
    show (i-↑t-sender n)%26=(i+↑(date n)-↑t)%26 by unfold inlet Phase.lip at u;omega]

theorem behind (k : Nat) (i : Int) (w : i< -↑k) :
    run (seed n false) (date n+k) i=rest n (date n+k) i := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero]
    exact lower n (by omega) i (by have := here n;omega)
  | succ k ih =>
    rw [← Nat.add_assoc,run,step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega),
      rest,rest,rest,rest,next]
    congr 2 <;> omega

theorem visible {t : Nat} (h : t≤deadline n) (i : Int) (w : i≤ -87) :
    run (seed n false) t i=clock (↑(deadline n)-↑t) i := by
  rw [← day]
  by_cases e : t≤date n
  · by_cases l : i-↑t<inlet n
    · exact lower n e i l
    exact carrier n i (by omega) w
  rw [show t=date n+(t-date n) by omega]
  exact behind n _ _ (by unfold deadline at h;omega)

theorem exclude {t : Nat} (h : t+85=deadline n) : run (seed n false) t (-65)=true := by
  have l : t<date n := by unfold deadline at h;omega
  have e := Phase.pair (Phase.loaded (sender n) false) n l (inlet n) (by exact Int.le_refl _)
    (by change inlet n<inlet n+2;omega)
  rw [← east n false t _ (by omega),frame,show inlet n+↑t= -65 by
    have := here n;unfold deadline at h;omega,inlet,Int.sub_self,lane,HiddenTile.clock,
    show t%17=12 by unfold deadline date Phase.transit at h;omega] at e
  exact e

end Rule30.ForwardLoom.Bend
