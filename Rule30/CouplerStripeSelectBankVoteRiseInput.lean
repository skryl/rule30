import Rule30.CouplerStripeSelectBankVoteRiseTransport

/-! Three literal cells suffice to realize all four
successive answer pairs together with either target bit. The
western continuation is untouched. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

abbrev Patch (x : Row) (k n : Nat) :=
  Flow.Patch x (Depth.base true) (Depth.slot k) n

variable {x y : Row} {k n : Nat}

theorem agree (h : Patch x k n) {p : Nat} (g : Patch y k p) : Shared (Depth.slot k+1) x y :=
  fun i l => (Flow.outside h i l).trans (Flow.outside g i l).symm

theorem input (h : 8≤k) (g : Patch x k n) : Pivot.Enabled x := by
  have f : Shared (-14) x (Depth.base true) :=
    fun i e => Flow.outside g i (by unfold Depth.slot;omega)
  have z (i : Int) (u : -14≤i) (w : i<0) := (f i u).trans (Depth.origin _ _ w)
  exact ⟨⟨fun i u => f _ (by omega),z _ (by decide) (by decide),z _ (by decide) (by decide)⟩,
    z _ (by decide) (by decide),Flow.patchEdge (Flow.negative k) g⟩

theorem original (k n : Nat) : Patch (Depth.base true) k n := fun _ _ => rfl

theorem blank (t k : Nat) :
    ∃y,Patch y k 2 ∧ primary y t k=false ∧ secondary y t k=false := by
  obtain ⟨y,f,u,v⟩ := Flow.setTwo (Depth.base true) (Depth.slot k) t false false
  exact ⟨y,f,v,u⟩

theorem signs (s t k : Nat) (a : Bool) :
    ∃b c,∀x n,Patch x k n → test x t k=signal x s k a b c := by
  obtain ⟨y,f,u,v⟩ := blank t k
  exact ⟨_,_,fun _ _ g => signed (agree g f) u v s a⟩

theorem trial (s t k : Nat) (a v w z : Bool) :
    ∃y,Patch y k 3 ∧ first y s k a=v ∧ second y s k a=w ∧ target y t k=z := by
  have h : Depth.slot k+1<31 := by have := Flow.negative k;omega
  obtain ⟨x,q,_,r,m,_⟩ := Flow.trial (Flow.beacon true) h (start s k a) (w ^^ v) v
  rw [show (w ^^ v ^^ v)=w from (show ∀p q : Bool,(p ^^ q ^^ q)=p by decide) _ _] at m
  obtain ⟨y,u,b⟩ := Flow.setOne x (Depth.slot k-2) t z
  have e : Shared (Depth.slot k-1) y x := fun i l => u i (by omega)
  refine ⟨y,?_,(Flow.equalOutput e _ _ _ (by unfold Flow.site;omega)).trans r,
    (Flow.equalOutput e _ _ _ (by unfold Flow.site;omega)).trans m,b⟩
  intro i l
  rw [u i (by unfold Flow.site at l;omega)]
  exact q i (by unfold Flow.site at *;omega)

end Rule30.WriteChain.Select.Bank.Vote.Rise
