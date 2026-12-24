import Rule30.CouplerStripeSelectBankRelayMode

/-! Find two phases with different incoming pulses and the same
receiver mode. Two marker streams cannot stay complementary across
an even shift, because neither stream has consecutive markers. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank

variable {x : Row} {i j p h s u : Nat}

theorem conflict (a b r t : Bool) (e : a≠b)
    (f : (!a && !r)≠(!b && !t)) : (!a && !r)=(!a) := by
  decide +revert +kernel

theorem meet (g : Source x s j h) (l : s≤u) (z : p%2=0) :
    ∃v,u≤v ∧ v≤u+p ∧ mode x j v=mode x j (v+p) := by
  apply Classical.byContradiction
  intro bad
  have e (v : Nat) (a : u≤v) (b : v≤u+p) :
      mode x j v≠mode x j (v+p) := fun f => bad ⟨v,a,b,f⟩
  have f (v : Nat) (a : u≤v) (b : v<u+p) : mode x j (v+1)=(!mode x j v) := by
    have w := e (v+1) (by omega) (by omega)
    rw [show v+1+p=v+p+1 by omega,modeStep g (by omega),modeStep g (by omega)] at w
    rw [modeStep g (by omega)]
    exact conflict _ _ _ _ (e _ a (by omega)) w
  have b (k : Nat) (a : 2*k≤p) : mode x j (u+2*k)=mode x j u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show u+2*(k+1)=u+2*k+1+1 by omega,f _ (by omega) (by omega),
        f _ (by omega) (by omega),Bool.not_not,ih (by omega)]
  have m := b (p/2) (by omega)
  rw [show 2*(p/2)=p by omega] at m
  exact e _ (by omega) (by omega) m.symm

theorem find (a : Rail.Pair x s i j p h) (g : Source x s j h)
    (l : s≤u) (z : p%2=0) :
    ∃v,u≤v ∧ v<u+p+j ∧ mode x j v=mode x j (v+p) ∧
      feed x v j≠feed x (v+p) j := by
  obtain ⟨b,c,d,e⟩ := meet g l z
  obtain ⟨v,w,r,f⟩ := Rail.witness a (u:=b) (by omega)
  apply Classical.byContradiction
  intro bad
  have a (y : Nat) (g₁ : b≤y) (g₂ : y≤v) (m : mode x j y=mode x j (y+p)) :
      feed x y j=feed x (y+p) j :=
    Classical.byContradiction (fun n => bad ⟨y,by omega,by omega,m,n⟩)
  have q (y : Nat) (g₁ : b≤y) (g₂ : y≤v) : mode x j y=mode x j (y+p) := by
    induction g₁ with
    | refl => exact e
    | step r ih =>
      rename_i y
      have ry : b≤y := r
      rw [show y+1+p=y+p+1 by omega,modeStep g (by omega),modeStep g (by omega),
        a _ r (by omega) (ih (by omega)),ih (by omega)]
  exact f (a _ w (by omega) (q _ w (by omega)))

end Rule30.WriteChain.Select.Bank.Relay
