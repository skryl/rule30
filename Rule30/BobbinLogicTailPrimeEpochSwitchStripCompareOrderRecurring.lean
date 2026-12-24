import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderDepth

/-! For each depth, one fixed delay, one moving site, one phase
and one fixed number of passes recur arbitrarily late. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake

private theorem choose (F : Nat → Nat → Prop) (b : Nat)
    (h : ∀n,∃t i : Nat,n≤t ∧ i≤b ∧ F i t) :
    ∃i,i≤b ∧ ∀n,∃t,n≤t ∧ F i t := by
  induction b with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    intro n
    obtain ⟨t,i,a,l,z⟩ := h n
    rw [show i=0 by omega] at z
    exact ⟨t,a,z⟩
  | succ b ih =>
    by_cases e : ∀n,∃t,n≤t ∧ F (b+1) t
    · exact ⟨_,Nat.le_refl _,e⟩
    obtain ⟨u,g⟩ := Classical.not_forall.mp e
    have z (n : Nat) : ∃t i : Nat,n≤t ∧ i≤b ∧ F i t := by
      obtain ⟨t,i,a,l,p⟩ := h (n+u)
      by_cases f : i=b+1
      · subst i
        exact False.elim (g ⟨t,by omega,p⟩)
      exact ⟨t,i,by omega,by omega,p⟩
    obtain ⟨i,l,p⟩ := ih z
    exact ⟨i,by omega,p⟩

variable {x : Row} {q : Bool} {p : Nat} {t z : Nat} {i : Int}

theorem limited (h : valid x [] q) (pos : 0<p) (r : relay x p t z i) :
    i≤2*↑(t/5:Nat)+2+↑(cap p) ∧ 2*↑(z/5:Nat)<i := by
  obtain ⟨l,g,a⟩ := r
  constructor
  · have v := (g t (Nat.le_refl _) (by omega)).1
    apply Int.le_of_not_gt
    intro large
    exact outside h pos t (fun k b => (v k (by omega)).trans (later _ _ _ _).symm)
  apply Int.lt_of_not_ge
  intro small
  exact a.2.1 ((inside h p z i small).trans (later _ _ _ _))

private def Address (x : Row) (p k t : Nat) :=
  ∃z, relay x p t z (2*↑(t/5:Nat)+↑(k/5:Nat)) ∧ k%5=t%5

private theorem locate (h : valid x [] q) (d : Nat) :
    ∃p k : Nat, 0<p ∧ p%2=0 ∧ p≤2*2^(d+2) ∧ d<k/5 ∧ k/5≤2+cap p ∧
      ∀n,∃t,n≤t ∧ Address x p k t := by
  let F := fun p t : Nat => 0<p ∧ p%2=0 ∧
    ∃z : Nat,∃i : Int,2*↑(t/5:Nat)+↑d<i ∧ relay x p t z i
  have v (n : Nat) : ∃t p : Nat,n≤t ∧ p≤2*2^(d+2) ∧ F p t := by
    obtain ⟨p,t,z,i,a,b,c,g,e,r⟩ := deep h n d
    exact ⟨t,p,g,c,a,b,z,i,e,r⟩
  obtain ⟨p,b,w⟩ := choose F _ v
  obtain ⟨_,_,a,l,_⟩ := w 0
  let G := fun k t : Nat => d<k/5 ∧ k/5≤2+cap p ∧ Address x p k t
  have f (n : Nat) : ∃t k : Nat,n≤t ∧ k≤5*(2+cap p)+4 ∧ G k t := by
    obtain ⟨t,u,_,_,z,i,L,g⟩ := w n
    have o := (limited h a g).1
    let k := 5*(i-2*↑(t/5:Nat)).toNat+t%5
    refine ⟨t,k,u,by unfold k;omega,by unfold k;omega,by unfold k;omega,
      z,?_,by unfold k;omega⟩
    rwa [show 2*↑(t/5:Nat)+↑(k/5:Nat)=i by unfold k;omega]
  obtain ⟨k,_,g⟩ := choose G _ f
  obtain ⟨_,_,A,B,_⟩ := g 0
  exact ⟨p,k,a,l,b,A,B,fun n => by
    obtain ⟨t,f,_,_,u⟩ := g n
    exact ⟨t,f,u⟩⟩

theorem recurring (h : valid x [] q) (d : Nat) :
    ∃p j a b : Nat,0<p ∧ p%2=0 ∧ p≤2*2^(d+2) ∧ d<j ∧ j≤2+cap p ∧
      a<5 ∧ 2≤b ∧ b≤5*j+4 ∧ ∀n,∃m : Nat,n≤m ∧
        relay x p (5*m+a) (5*m+a+b) (2*↑m+↑j) := by
  obtain ⟨p,k,pos,g,l,v,u,s⟩ := locate h d
  let F := fun b m : Nat => 2≤b ∧ relay x p (5*m+k%5) (5*m+k%5+b) (2*↑m+↑(k/5:Nat))
  have e (n : Nat) : ∃m b : Nat,n≤m ∧ b≤5*(k/5)+4 ∧ F b m := by
    obtain ⟨t,q,z,r,f⟩ := s (5*n)
    have y := (limited h pos r).2
    have b := r.1
    refine ⟨t/5,z-t,by omega,by omega,by omega,?_⟩
    rwa [show 5*(t/5)+k%5=t by omega,show t+(z-t)=z by omega]
  obtain ⟨b,w,f⟩ := choose F _ e
  obtain ⟨_,_,b0,_⟩ := f 0
  exact ⟨p,k/5,k%5,b,pos,g,l,v,u,by omega,b0,w,fun n => by
    obtain ⟨m,h,_,r⟩ := f n
    exact ⟨m,h,r⟩⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
