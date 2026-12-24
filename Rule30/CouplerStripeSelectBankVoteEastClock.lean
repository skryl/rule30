import Rule30.CouplerStripeSelectBankVoteEastSeed

/-! A clock compares a finite interval with its initial
contents on a fixed phase. Its first return determines all further
matches, and has a computable bound from the input length. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Clock (x : Row) (s : Nat) := 0<s ∧ s%32=0 ∧ Cycle x (-14) s

structure Scale (x : Row) (p : Nat) : Prop where
  clock : Clock x p
  first : ∀s : Nat,Clock x s → p≤s

variable {x : Row} {j s p : Nat}

theorem localTest (h : Seed x j) (s : Nat) :
    Clock x s ↔ 0<s ∧ s%32=0 ∧ ∀i : Int,-14≤i → i≤↑j → right x s i=x i := by
  constructor
  · exact fun z => ⟨z.1,z.2.1,fun _ l _ => z.2.2 _ l⟩
  rintro ⟨l,u,f⟩
  refine ⟨l,u,?_⟩
  intro i r
  by_cases v : i≤↑j
  · exact f i r v
  rw [quiet h _ _ (by omega),h.east _ (by omega)]

theorem lastCycle (h : Seed x j) : Cycle x j 1 := by
  intro i u
  by_cases e : i=↑j
  · rw [e,beacon h,h.last]
  rw [quiet h _ _ (by omega),h.east _ (by omega)]

theorem scheduled (h : Seed x j) : Clock x (2^(j+14)) := by
  have y := (lastCycle h).extend (j+14)
  rw [show (↑j:Int)-↑(j+14:Nat)= -14 by omega,Nat.one_mul] at y
  refine ⟨Nat.pow_pos (by decide),?_,y⟩
  rw [show j+14=5+(j+9) by omega,Nat.pow_add,show (2:Nat)^5=32 by decide]
  omega

theorem least (v : Clock x s) : ∃p,Scale x p := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases e : ∃u : Nat,u<s ∧ Clock x u
    · obtain ⟨u,l,g⟩ := e
      exact ih u l g
    exact ⟨s,v,fun u f => Nat.le_of_not_gt (fun y => e ⟨u,y,f⟩)⟩

theorem bounded (h : Seed x j) : ∃p,p≤2^(j+14) ∧ Scale x p := by
  have c := scheduled h
  obtain ⟨p,g⟩ := least c
  exact ⟨p,g.first _ c,g⟩

theorem multiple (h : Clock x p) (n : Nat) (l : 0<n) : Clock x (p*n) := by
  refine ⟨Nat.mul_pos h.1 l,?_,h.2.2.times n⟩
  rw [Nat.mul_mod,h.2.1,Nat.zero_mul,Nat.zero_mod]

theorem exactClock (h : Scale x p) (s : Nat) :
    Clock x s ↔ ∃n : Nat,0<n ∧ s=p*n := by
  constructor
  · intro f
    induction s using Nat.strongRecOn with
    | ind s ih =>
      have l := h.first _ f
      by_cases b : p=s
      · exact ⟨1,by decide,by omega⟩
      have e := h.clock.1
      have u := h.clock.2.1
      have r := f.2.1
      have y : Clock x (s-p) := by
        refine ⟨by omega,by omega,?_⟩
        intro i a
        have z := h.clock.2.2.later (s-p) i a
        rw [show p+(s-p)=s by omega] at z
        exact z.symm.trans (f.2.2 i a)
      obtain ⟨n,v,w⟩ := ih _ (by omega) y
      exact ⟨n+1,by omega,by rw [Nat.mul_succ];omega⟩
  rintro ⟨n,u,rfl⟩
  exact multiple h.clock n u

end Rule30.WriteChain.Select.Bank.Vote.East
