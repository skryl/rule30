import Rule30.WatchHeadLiftLaunch

/-! The leading pulse keeps moving through fresh records. Both
address choices recur with no threshold on elapsed time or space. -/
namespace Rule30.HeadLift
open Packet Ruler
open HeadFuse (Pair)

namespace Wave

theorem Pulse.nextBand {b : Pair} {n t i : Nat} (h : Pulse b n t i) :
    ∃ r z k,t<r ∧ r+age i≤t+29 ∧ Tap b n r z ∧ Pulse b (n+1) r k := by
  rcases h.tick with ⟨m,a,v,_⟩|⟨z,m,a,y,_⟩
  · obtain ⟨r,z,k,g,l,w,f⟩ := a.nextBand
    exact ⟨r,z,k,by omega,by omega,w,f⟩
  · have l := (data h.2.1).1.2.2.2.1
    exact ⟨_,_,_,by omega,by omega,a,y⟩
termination_by 28-age i
decreasing_by
  have l := (data a.2.1).1.2.2.2.1
  omega

theorem Pulse.nextBit {b : Pair} {n t i : Nat} (h : Pulse b n t i) (z : Bool) :
    ∃ m r,n≤m ∧ t<r ∧ r≤t+left i z+1 ∧ Tap b m r z := by
  rcases h.tick with ⟨k,a,_,v⟩|⟨u,k,f,y,e⟩
  · obtain ⟨m,r,l,g,w,s⟩ := a.nextBit z
    have q := v z
    exact ⟨m,r,l,by omega,by omega,s⟩
  by_cases eq : z=u
  · rw [eq]
    exact ⟨n,t+1,by omega,by omega,by omega,f⟩
  obtain ⟨m,r,l,g,w,s⟩ := y.nextBit z
  have q := e z eq
  exact ⟨m,r,by omega,by omega,by omega,s⟩
termination_by left i z
decreasing_by
  · exact v z
  exact e z eq

theorem Pulse.later {b : Pair} {n t i : Nat} (h : Pulse b n t i) (u : Nat) :
    ∃ m k,n≤m ∧ Pulse b m (t+u) k := by
  induction u with
  | zero => exact ⟨_,_,Nat.le_refl _,h⟩
  | succ u ih =>
    obtain ⟨m,k,l,a⟩ := ih
    rw [←Nat.add_assoc]
    rcases a.tick with ⟨k',w,_⟩|⟨_,k',_,w,_⟩
    · exact ⟨m,k',l,w⟩
    exact ⟨_,_,by omega,w⟩

end Wave

variable {b : Pair} {n t : Nat} {z : Bool}

theorem Tap.exclusive (h : Tap b n t z) : b.high=true := by
  cases a : b.high with
  | true => rfl
  | false => exact False.elim (h.1.2 (inactive b a _ (t+1) t (by omega)))

theorem Tap.time {m : Nat} {v : Bool} (h : Tap b n t z) (g : Tap b n m v) :
    t=m := by
  have a : ¬t<m := fun e => h.1.2 (g.1.1 _ e)
  have c : ¬m<t := fun e => g.1.2 (h.1.1 _ e)
  omega

theorem Tap.unique {m : Nat} {v : Bool} (h : Tap b n t z) (g : Tap b n m v) :
    t=m ∧ z=v := by
  have e := h.time g
  subst m
  exact ⟨rfl,h.2.2.1.symm.trans g.2.2.1⟩

theorem Tap.next {k : Nat} (h : Tap b n t z)
    (p : Wave.Pulse b (n+1) t k) :
    ∃ r v m,t+15≤r ∧ r≤t+29 ∧ Tap b (n+1) r v ∧ Wave.Pulse b (n+2) r m := by
  obtain ⟨r,v,m,_,l,e,f⟩ := p.nextBand
  have q := forward (installed b n) ((quietStep _ _ _).mpr h.1.1)
  have d : ¬r<t+15 := fun u => e.1.2 (q r u)
  exact ⟨_,_,_,by omega,by omega,e,f⟩

theorem start (h : b.high=true) :
    ∃ r z k,110≤r ∧ r≤124 ∧ Tap b 2 r z ∧ Wave.Pulse b 3 r k := by
  have e : b=trigger := by cases b;decide +revert +kernel
  obtain ⟨r,z,k,_,l,a,p⟩ := (issued b h).nextBand
  have q : Quiet (input b) (cut 2) (state 2) 95 := by rw [e];exact approach
  have g := forward (installed b 1) ((quietStep _ 2 _).mpr q)
  have u : ¬r<95+15 := fun w => a.1.2 (g r w)
  exact ⟨_,_,_,by omega,by omega,a,p⟩

theorem forever (h : b.high=true) (m : Nat) :
    ∃ r z k,110+15*m≤r ∧ r≤124+29*m ∧
      Tap b (m+2) r z ∧ Wave.Pulse b (m+3) r k := by
  induction m with
  | zero => exact start h
  | succ m ih =>
    obtain ⟨t,z,k,l,u,a,p⟩ := ih
    obtain ⟨r,v,j,w,e,d,f⟩ := a.next p
    exact ⟨_,_,_,by omega,by omega,d,f⟩

theorem recurring (h : b.high=true) (t : Nat) (l : 95≤t) (z : Bool) :
    ∃ m r,2≤m ∧ t<r ∧ r≤t+(if z then 125 else 70) ∧ Tap b m r z := by
  obtain ⟨n,i,a,p⟩ := (issued b h).later (t-95)
  rw [show 95+(t-95)=t by omega] at p
  obtain ⟨m,r,u,v,w,g⟩ := p.nextBit z
  have d := (Wave.data p.2.1).1.2.2.2.2
  exact ⟨_,_,by omega,v,by cases z <;> simp at * <;> omega,g⟩

theorem exact (b : Pair) (m : Nat) : (∃ t z,Tap b (m+2) t z) ↔
    (b.u && frame (input b) 2 (-15))=true := by
  rw [decision]
  constructor
  · rintro ⟨_,_,h⟩
    exact h.exclusive
  intro h
  obtain ⟨r,z,_,_,_,e,_⟩ := forever h m
  exact ⟨r,z,e⟩

end Rule30.HeadLift
