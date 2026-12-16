import Rule30.CopperGuardPostStrip

/-! Any periodic western exterior bounds the launch support's
distance beyond the expanding causal cone. -/
namespace Rule30.Copper.GuardPost
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 830000


variable {x : Row} {a p : Nat}

theorem west (h : Exterior x a p) (j : Int) (l : j < -↑a) : x (j-↑p)=x j := by
  have f := h (-1-j-↑a).toNat
  rwa [show (-1:Int)-↑(a+(-1-j-↑a).toNat+p:Nat)=j-↑p by omega,
    show (-1:Int)-↑(a+(-1-j-↑a).toNat:Nat)=j by omega] at f

theorem scale (h : Exterior x a p) (m : Nat) : Exterior x a (p*m) := by
  induction m with
  | zero => intro k;rw [Nat.mul_zero,Nat.add_zero]
  | succ m ih =>
    intro k
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.add_assoc a k (p*m),h (k+p*m),←Nat.add_assoc]
    exact ih k

theorem live (h : Exterior x a p) (j : Int) (t : Nat) (l : j+↑t < -↑a) :
    run x t (j-↑p)=run x t j := by
  rw [show j-↑p= -↑p+j by omega]
  change view (run x t) (-↑p) j=run x t j
  rw [←HiddenTile.Fir.view_run]
  apply light_cone
  intro i _ u
  rw [view,show -↑p+i=i-↑p by omega]
  exact west h i (by omega)

theorem forbidden {k t c : Nat} (h : Exterior x a p)
    (r : Exterior (control 0) c p) (b : 37713≤p)
    (l : t+a+c+p+161≤64360*k) : ¬Support x t k := by
  intro s
  apply displaced k
  intro j u v
  by_cases e : -64361*↑k≤j
  · exact matchControl _ _ v e
  have z := live h (160+↑k+(j+↑p)) t (by omega)
  have y := west r (j+↑p) (by omega)
  rw [show (160:Int)+↑k+(j+↑p)-↑p=160+↑k+j by omega,s _ u v,s _ (by omega) (by omega),
    matchControl k (j+↑p) (by omega) (by omega)] at z
  rw [Int.add_sub_cancel] at y
  exact z.trans y.symm

/-- A common bound for all tapes with the same western onset and period. -/
theorem limited (a p : Nat) (l : 0<p) :
    ∃K,∀(x : Row),Exterior x a p → ∀t k : Nat,t+K≤64360*k → ¬Support x t k := by
  obtain ⟨c,q,g,_,r⟩ := exterior 0
  let M := p*q*37713
  have b : 37713≤M := Nat.le_mul_of_pos_left _ (Nat.mul_pos l g)
  have f : Exterior (control 0) c M := by
    unfold M
    rw [Nat.mul_comm p q,Nat.mul_assoc]
    exact scale r _
  refine ⟨a+c+M+161,?_⟩
  intro y w t k u
  have z : Exterior y a M := by
    unfold M
    rw [Nat.mul_assoc]
    exact scale w _
  exact forbidden z f b (by omega)

end Rule30.Copper.GuardPost
