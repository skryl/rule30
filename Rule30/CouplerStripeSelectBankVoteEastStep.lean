import Rule30.CouplerStripeSelectBankVoteEastTruth

/-! Either a two-bit decision advances the scan or the
same slot is used a second time. In the latter case its answer
is transported with a fixed polarity for both possible values. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Repeat (x : Row) (s k : Nat) (p : Bool) : Prop where
  odd : Link x s k true
  even : Link x (s+s) k false
  ordered : Rise.start s k true<Rise.follow x s k true ∧ Rise.follow x s k true<s+s
  reuses : Depth.data (right x (s+s)) k=(Rise.first x s k true ^^ p)
  writes : Rise.first x (s+s) k false=(!(Rise.first x s k true ^^ p))
  path : Depth.Carries (right x (Rise.start s k true)) k (s+s-Rise.start s k true) p

variable {x : Row} {j k s r : Nat} {a b : Bool}

theorem retained (h : Seed x j) (u : Visit x s k true) (v : Visit x (s+s) k false) :
    ∃p,∀y,Shared (Depth.slot k+1) y x → Repeat y s k p := by
  let t := Rise.start s k true
  let p := Rise.primary x t k ^^ Rise.primary x (s+s) k
  have z := time (launch h u) (budget h u)
  have w : t<s+s := Nat.lt_trans z.1 z.2
  have e : t+(s+s-t)=s+s := Nat.add_sub_of_le (Nat.le_of_lt w)
  have c : Depth.Carries (right x t) k (s+s-t) p := by
    apply Depth.retain
    rw [←Switch.Register.add,e]
    exact (show ∀b c : Bool,c=(b ^^ (b ^^ c)) by decide) _ _
  refine ⟨p,?_⟩
  intro y g
  have d := kept h v g
  have f : Depth.Carries (right y t) k (s+s-t) p :=
    fun _ v => c _ (fun i l => (v i l).trans (g.after t i l))
  have r := f (right y t) (fun _ _ => rfl)
  rw [←Switch.Register.add,e] at r
  have m : Depth.data (right y (s+s)) k=(Rise.first y s k true ^^ p) := by
    rw [Rise.readFirst]
    exact r
  have a := kept h u g
  exact ⟨a,d,time a (budget h u),m,by rw [d.answer,m],f⟩

def Step (x : Row) (s k : Nat) (a : Bool) (r : Nat) (b : Bool) :=
  (∃p q,Supports x s k a p q ∧ Branch x s k a p q r b) ∨
  (k=r ∧ a=true ∧ b=false ∧ ∃p,∀y,Shared (Depth.slot k+1) y x → Repeat y s k p)

theorem step (h : Seed x j) (u : Visit x s k a) (v : Visit x (s+s) r b) :
    Step x s k a r b := by
  rcases order h u v with l|⟨rfl,rfl,rfl⟩
  · obtain ⟨p,q,w⟩ := advancing h u v l
    exact Or.inl ⟨p,q,w,actual h v w⟩
  exact Or.inr ⟨rfl,rfl,rfl,retained h u v⟩

end Rule30.WriteChain.Select.Bank.Vote.East
