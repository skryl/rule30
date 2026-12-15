import Rule30.QuickStopFreeMapPair

/-! Exact classification under arbitrary continuation.
Thirty is the first initial width that can force permanent
waiting. The sharp upper bound on the earliest achievable
break among the other profiles is 109 ordinary ticks. -/
namespace Rule30.Quick.Stop.Free.Port.Map
open Port.Queue (Stable)

def time (i : Nat) := if choose (i%128)=2 then 32 else 43
def fires (i : Nat) := decide (i≠682) && !switch i

variable {x : Row} {i : Nat}

theorem fixed (h : Profile x i) (l : i<1024) (f : fires i=true) : Loss x (time i) := by
  simp [fires,switch] at f
  unfold time
  by_cases b : forced i=true
  · have v : choose (i%128)=0 := (enterSecond ⟨_,l⟩ b).1
    rw [v,if_neg (by decide)]
    exact nextRound h l b
  have v : choose (i%128)≠0 := f.2.resolve_left (fun h => b (h.resolve_left f.1))
  have m := direct h v
  have e : choose (i%128)=2 ∨ choose (i%128)=3 := by
    rw [←now h] at v ⊢
    exact (cases_delay x).resolve_left v
  rcases e with g|g <;> rw [g] at m ⊢ <;> exact m

theorem coldIff (l : i<1024) :
    (∀ x,Profile x i → Stable x) ↔ i=682 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro z
    cases b : switch i
    · have g : fires i=true := by simp [fires,b,z]
      exact (fixed (member i 0) l g).unstable (h _ (member i 0))
    exact (breakAt (member _ _).1 l b (east _ _)).unstable (h _ (member _ _))
  rintro rfl x p
  exact frozen p

theorem forcedIff (l : i<1024) :
    (∀ x,Profile x i → ¬Stable x) ↔ fires i=true := by
  constructor
  · intro h
    by_cases z : i=682
    · subst i
      exact False.elim (h _ (member _ 0) (frozen (member _ _)))
    cases b : switch i
    · simp [fires,b,z]
    exact False.elim (h _ (member _ _) (stay (member _ _).1 l b (east _ _)).1)
  exact fun g _ p => (fixed p l g).unstable

theorem bothIff (l : i<1024) :
    (∃ x y,Profile x i ∧ Profile y i ∧ ¬Stable x ∧ Stable y) ↔ switch i=true := by
  constructor
  · rintro ⟨x,y,p,q,v,r⟩
    by_cases z : i=682
    · subst i;exact False.elim (v (frozen p))
    cases b : switch i
    · exact False.elim ((fixed q l (by simp [fires,b,z])).unstable r)
    rfl
  intro g
  obtain ⟨x,y,_,_,p,q,_,_,_,_,_,u,v⟩ := pair l g
  exact ⟨x,y,p,q,u.unstable,v⟩

theorem attainable (l : i<1024) (z : i≠682) :
    ∃ x t,Profile x i ∧ (∀ k>44,x k=false) ∧ t≤109 ∧ Loss x t := by
  cases b : switch i
  · exact ⟨row i 0,time i,member i 0,blank l (by decide),by unfold time;split <;> decide,
      fixed (member i 0) l (by simp [fires,b,z])⟩
  obtain ⟨x,y,_,t,p,_,_,_,v,_,s,h,_⟩ := pair l b
  exact ⟨x,t,p,fun k a => (v k a).1,s,h⟩

theorem firstWidth (n : Nat) :
    (∃ x,Primed x ∧ ∀ y : Row,(∀ i≤(n:Int),y i=x i) → Stable y) ↔ 30≤n := by
  constructor
  · rintro ⟨x,a,r⟩
    apply Nat.le_of_not_gt
    intro v
    obtain ⟨j,_,u⟩ := profile a
    obtain ⟨y,t,p,_,_,m⟩ := attainable (i:=j%512) (by omega) (by omega)
    apply m.unstable
    apply r
    intro i hi
    by_cases z : i≤0
    · obtain ⟨q,rfl⟩ : ∃ q : Nat,i= -↑q := ⟨(-i).toNat,by omega⟩
      rw [p.1.1,a.1]
    obtain ⟨q,rfl⟩ : ∃ q : Nat,i=1+↑q := ⟨(i-1).toNat,by omega⟩
    rw [p.2 q (by omega),u.2 q (by omega),Agree.truncate _ 29 _ (by omega),
      Agree.truncate (key j) 29 _ (by omega),show key (j%512)%2^29=key j%2^29 by unfold key;omega]
  intro l
  refine ⟨row 682 0,(member _ _).1,?_⟩
  intro y h
  apply frozen
  constructor
  · constructor
    · intro i;rw [h _ (by omega),(member _ _).1.1]
    rw [←(member 682 0).1.2]
    apply Twenty.equal_mod
    intro i b
    rw [low_bit _ (by omega),low_bit _ (by omega),move,move,h _ (by omega)]
  intro i b
  rw [h _ (by omega),(member _ _).2 i b]

theorem fastest (d : Nat) :
    (∀ i,i<1024 → i≠682 → ∃ x t,Profile x i ∧ t≤d ∧ reports x t) ↔ 109≤d := by
  constructor
  · intro h
    obtain ⟨x,t,p,l,r⟩ := h 960 (by decide) (by decide)
    apply Nat.le_of_not_gt
    intro a
    have m : ∀ k : Fin 11,¬(idle (k.val+7)=true ∧ idle (k.val+8)=true ∧
        idle (k.val+9)=true ∧ idle (k.val+10)=false ∧ idle (k.val+11)=true) := by
      decide +kernel
    obtain ⟨g,r⟩ := r
    have e (j : Nat) (z : j≤4) :
        run x (t-j) 3=idle (t%11+(11-j)) := by
      rw [lower p _ (by omega),idle,idle,show (t-j)%11=(t%11+(11-j))%11 by omega]
    rw [e 4 (by decide),e 3 (by decide),e 2 (by decide),e 1 (by decide),
      show run x t 3=idle (t%11+11) from e 0 (by decide)] at r
    exact m ⟨t%11,by omega⟩ r
  intro l i s z
  obtain ⟨x,t,p,_,k,h⟩ := attainable s z
  exact ⟨x,t,p,Nat.le_trans k l,(h.2.1 t).mpr rfl⟩

end Rule30.Quick.Stop.Free.Port.Map
