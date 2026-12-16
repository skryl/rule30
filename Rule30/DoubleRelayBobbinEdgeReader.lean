import Rule30.DoubleRelayBobbinEdgeMemory

/-! Exact output of the finite transducer. No false positive before
the first generated choice, nor during any later round. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
set_option Elab.async false

variable {n : Nat} {x : Nat → Bool}

private theorem up (h : 0<n) (g : Trace n x) (t : Nat) :
    send (window x t)=true ↔ Rise x t := by rw [sent,short h g]

private theorem down (h : 0<n) (g : Trace n x) (u : Nat) :
    receive (window x (u+1))=true ↔ Fall x u := by
  simp only [received,long h g,Nat.succ.injEq,exists_eq_left']

private theorem different {t : Nat} (a : Rise x t) (b : Fall x t) : False := by
  have e := a.2.2.2
  rw [b.2.2.2] at e
  contradiction

private theorem save (x : Nat → Bool) (t : Nat) (a : Rise x t) :
    window x t 2=x (t-2) := by
  have := a.1
  change (if 2≤t then x (t-2) else false)=_
  rw [if_pos (by omega)]

theorem untilFall (h : 0<n) (g : Trace n x) (u : Nat) (f : Fall x u) (b : Bool) :
    Pending x (u+1) b ↔ ∃t,Edges x t u ∧ x (t-2)=b := by
  constructor
  · rintro ⟨t,l,a,e,z⟩
    have r := (up h g t).mp a
    have p : t≠u := fun c => different (c ▸ r) f
    rw [save _ _ r] at e
    refine ⟨t,⟨r,f,by omega,?_⟩,e⟩
    intro v j k q
    exact (z (v+1) (by omega) (by omega)).2 ((down h g _).mpr q)
  rintro ⟨t,e,b⟩
  have r := e.1
  have p := e.2.2.1
  refine ⟨t,by omega,(up h g _).mpr r,by rwa [save _ _ r],?_⟩
  intro q a c
  constructor
  · intro y
    have d := (up h g _).mp y
    obtain ⟨k,rfl,rfl⟩ := (edges h g _ _).mp e
    have l : q<clock grow n (k+1+1) := by
      have := positive n (k+1) h
      rw [middle] at c
      rw [clock]
      omega
    have w := (within h g _ _ a (Nat.le_of_lt l) d.2.1).1.mp d
    exact Nat.ne_of_lt l w
  intro y
  obtain ⟨v,rfl,u'⟩ := (received x q).mp y
  have m := (long h g _).mp u'
  by_cases l : v=t
  · subst v;exact different r m
  exact e.2.2.2 v (by omega) (by omega) m

private theorem lookup (h : 0<n) (g : Trace n x) (t u : Nat) (e : Edges x t u) :
    window x (u+1) (if x (t-2) then 17 else 1)=x (shared x t u) := by
  have l : 16≤u := by
    have a := e.2.2.1
    obtain ⟨k,rfl,_⟩ := (edges h g t u).mp e
    have := positive n k h
    rw [clock] at a
    omega
  rw [shared]
  split
  · change (if 17≤u+1 then x (u+1-17) else false)=_
    rw [if_pos (by omega),show u+1-17=u-16 by omega]
  change (if 1≤u+1 then x (u+1-1) else false)=_
  rw [if_pos (by omega),Nat.add_sub_cancel,Nat.sub_zero]

theorem reports (h : 0<n) (g : Trace n x) (u : Nat) (a b : Bool) :
    eventAt x (u+1)=some (a,b) ↔
      ∃k,u=middle n (k+1) ∧ decision grow n k=a ∧ decision grow n k=b := by
  rw [fires,down h g]
  constructor
  · rintro ⟨f,p,v⟩
    obtain ⟨t,e,c⟩ := (untilFall h g _ f _).mp p
    rw [←c,lookup h g t u e] at v
    obtain ⟨k,_,q,_,_,d,r⟩ := (output h g t u).mp e
    exact ⟨k,q,d.symm.trans c,r.symm.trans v⟩
  rintro ⟨k,rfl,rfl,rfl⟩
  have e := (edges h g _ _).mpr ⟨k,rfl,rfl⟩
  have z := (times h g k).2.2
  refine ⟨e.2.1,(untilFall h g _ e.2.1 _).mpr ⟨_,e,z.1⟩,?_⟩
  rw [←z.1,lookup h g _ _ e,z.2,z.1]

theorem exactReader (h : 0<n) (g : Trace n x) (u : Nat) (a b : Bool) :
    (feed (machine x u) (x u)).2=some (a,b) ↔
      ∃k,u=middle n (k+1)+1 ∧ decision grow n k=a ∧ decision grow n k=b := by
  rw [hardware]
  cases u with
  | zero => simp [eventAt,deliver,memory]
  | succ u => simp only [reports h g,Nat.succ.injEq]

end Rule30.DoubleRelay.Bobbin.Eight.Edge
