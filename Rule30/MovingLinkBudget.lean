import Rule30.MovingLinkCost

/-! Along a discrepancy chain the correction terms telescope. This
gives a much smaller time budget than using the worst phase every time. -/
namespace Rule30.MovingLink.Angle
variable {x : Row} {a i j : Int} {t u n : Nat}

def key (a : Int) (t : Nat) (i : Int) := 53*ref a (i-1) t+533

private theorem index {h : Nat}
    (e : rank t i=rank u j+↑h) (l : h≤106) :
    (key a t i-h)%533=key a u j%533 := by
  have q : ((↑(key a t i-h:Nat):Int)%533)=(↑(key a u j):Int)%533 := by
    have f : (↑(key a t i-h:Nat):Int)=↑(key a u j)+533*
        (4*((u:Int)-t)+53*((a+(j-1)-41*↑u)/533-(a+(i-1)-41*↑t)/533)) := by
      unfold rank at e
      unfold key ref
      omega
    rw [f,Int.add_mul_emod_self_left]
  omega

private theorem loss {h k p : Nat} (e : rank t i=rank u j+↑h)
    (l : 0<h) (r : h≤106) (b : past p≤263) (f : t+k=u+past p) :
    h=amount p k ∨ h=amount p k+53 := by
  have q : ((↑(h-1:Nat):Int)%53)=(↑(41*(318+k-past p)-1:Nat):Int)%53 := by
    have g : (↑(h-1:Nat):Int) = ↑(41*(318+k-past p)-1:Nat)+53*(i-j-246) := by
      unfold rank at e
      omega
    rw [g,Int.add_mul_emod_self_left]
  unfold amount
  omega

/-- Amortized inequalities for one descent step. -/
theorem pay (w : Wrong x a t i) (l : 263≤t) :
    ∃ (u : Nat) (j : Int) (h : Nat), Wrong x a u j ∧ 0<h ∧ h≤106 ∧ rank t i=rank u j+↑h ∧
      533*t+backCost (key a u j)≤533*u+305*h+backCost (key a t i) ∧
      533*u+aheadCost (key a u j)≤533*t+172*h+aheadCost (key a t i) := by
  let p := ref a (i-1) t
  have q : p<533 := by unfold p ref;omega
  have b : past p≤263 := (marginsBound ⟨p,q⟩).1
  obtain ⟨u,j,f,g,v,m,r⟩ := near w (Nat.le_trans b l)
  let h := (rank t i-rank u j).toNat
  let k := u+past p-t
  have y : rank t i=rank u j+↑h := by unfold h;omega
  change t≤u+past p at f
  change u≤t+future p at g
  have s : t+k=u+past p := by unfold k;omega
  have z := loss y (by omega) (by omega) b s
  obtain ⟨c,d⟩ := priced q (by omega : k≤past p+future p) z
  obtain ⟨c',d'⟩ := cost_mod (index (a:=a) y (by omega))
  change 533*past p+backCost (key a t i-h)≤533*k+305*h+backCost (key a t i) at c
  change 533*k+aheadCost (key a t i-h)≤533*past p+172*h+aheadCost (key a t i) at d
  exact ⟨u,j,h,v,by omega,by omega,y,by omega,by omega⟩

theorem spend (w : Wrong x a t i)
    (l : 305*(n+105)+backCost (key a t i)+533*263≤533*t) :
    ∃ u j, Wrong x a u j ∧ rank u j+↑n≤rank t i ∧
      533*u+aheadCost (key a u j)≤533*t+172*(n+105)+aheadCost (key a t i) := by
  induction n using Nat.strongRecOn generalizing t i with
  | ind n ih =>
    by_cases b : n=0
    · exact ⟨t,i,w,by omega,by omega⟩
    obtain ⟨u,j,h,v,f,g,e,r,s⟩ := pay w (by omega)
    by_cases z : n≤h
    · exact ⟨u,j,v,by omega,by omega⟩
    obtain ⟨y,k,c,d,q⟩ := ih (n-h) (by omega) v (by omega)
    exact ⟨y,k,c,by omega,by omega⟩

theorem budget (w : Wrong x a t i)
    (l : 305*n+696491≤533*t) :
    ∃ u j, Wrong x a u j ∧ rank u j+↑n≤rank t i ∧
      533*u≤533*t+172*n+280203 := by
  have f := back_small (key a t i)
  have g := ahead_small (key a t i)
  obtain ⟨u,j,v,q,e⟩ := spend (n:=n) w (by omega)
  exact ⟨u,j,v,q,by omega⟩

end Rule30.MovingLink.Angle
