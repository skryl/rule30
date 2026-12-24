import Rule30.CouplerStripeSelectBankVoteDepthPair

/-! The reference signal on ray seven is low after its
short initialization. A marker can therefore supply the high
cell that effects the final polarity correction. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
attribute [local irreducible] Carrier.ray

def bench (p : Bool) (t i : Nat) :=
  (Select.evolve (word true p true true <<< 20) t).testBit (20+i-2*t)

theorem fast (p : Bool) (t i : Nat) (h : t≤10) : ray (base p) t i=bench p t i := by
  have g : Select.Match (base p) (-20) (word true p true true <<< 20) (21+i+2*t) := by
    intro j _
    rw [base,seed,Nat.testBit_shiftLeft]
    by_cases e : 20≤j
    · rw [if_pos (by omega),decide_eq_true e,Bool.true_and,
        show (-20+↑j:Int).toNat=j-20 by omega]
    rw [if_neg (by omega),decide_eq_false e,Bool.false_and]
  have z := Select.sound g t (20+i-2*t) (by omega)
  rw [Switch.Register.west,show (-20:Int)+↑(20+i-2*t:Nat)+2*↑t=↑i by omega] at z
  exact z

theorem known (p : Bool) :
    bench p 5 7=false ∧
    (p=true → bench p 6 7=false ∧ bench p 7 7=false) ∧
    bench p 8 7=false ∧ bench p 9 7=false ∧
    ∀i : Fin 8,bench p 10 i.val=bench p 8 i.val := by
  decide +revert +kernel

theorem sample (p : Bool) :
    ray (base p) 5 7=false ∧
    (p=true → ray (base p) 6 7=false ∧ ray (base p) 7 7=false) ∧
    ray (base p) 8 7=false ∧ ray (base p) 9 7=false ∧
    ∀i : Fin 8,ray (base p) 10 i.val=ray (base p) 8 i.val := by
  obtain ⟨a,b,c,d,e⟩ := known p
  refine ⟨(fast p 5 7 (by decide)).trans a,?_,(fast p 8 7 (by decide)).trans c,
    (fast p 9 7 (by decide)).trans d,?_⟩
  · intro h
    exact ⟨(fast p 6 7 (by decide)).trans (b h).1,(fast p 7 7 (by decide)).trans (b h).2⟩
  intro i
  exact ((fast p 10 i.val (by decide)).trans (e i)).trans (fast p 8 _ (by decide)).symm

theorem alternate (p : Bool) (t : Nat) (l : 8≤t) (i : Int) (u : i≤7) :
    ray (base p) (t+2) i=ray (base p) t i := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    by_cases e : t+1=8
    · rw [e]
      by_cases h : i<0
      · rw [blank _ _ _ h,blank _ _ _ h]
      have v := (sample p).2.2.2.2 ⟨i.toNat,by omega⟩
      dsimp only at v
      rw [show (↑i.toNat:Int)=i by omega] at v
      exact v
    have a := ih (by omega)
    rw [show t+1+2=t+2+1 by omega,Carrier.advance _ (t+2) i,Carrier.advance _ t i,a _ (by omega),
      a _ (by omega),a i u]

theorem absent (p : Bool) (t : Nat) (l : 8≤t) : ray (base p) t 7=false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t=8
    · rw [e];exact (sample p).2.2.1
    by_cases f : t=9
    · rw [f];exact (sample p).2.2.2.1
    have u := alternate p (t-2) (by omega) 7 (by decide)
    rw [show t-2+2=t by omega] at u
    exact u.trans (ih (t-2) (by omega) (by omega))

def Clear (p : Bool) (k : Nat) := 5≤k ∨ p=true ∨ k=2

theorem vacant {p : Bool} {k : Nat} (u : 2≤k) (h : Clear p k) :
    ray (base p) (k+3) 7=false := by
  by_cases l : 5≤k
  · exact absent p _ (by omega)
  by_cases e : k=2
  · rw [e];exact (sample p).1
  have m := (sample p).2.1 (h.resolve_left l |>.resolve_right e)
  obtain b|b : k+3=6 ∨ k+3=7 := by omega
  · rw [b];exact m.1
  rw [b];exact m.2

end Rule30.WriteChain.Select.Bank.Vote.Depth
