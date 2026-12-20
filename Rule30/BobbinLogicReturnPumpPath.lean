import Rule30.BobbinLogicReturnPumpSplit

/-! Pumping within the periodic part of a parse. We first bound
subtrees entirely inside the repeated prefix. Their bound is
independent of the arbitrary suffix. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
set_option Elab.async false

variable {q B : Nat} {g : Grammar q} {u v w : Node q}

def Inside (g : Grammar q) (u v : Node q) :=
  Link g u v ∧ u.tail=v.tail ∧ v.span<u.span

theorem Inside.trans (a : Inside g u v) (b : Inside g v w) : Inside g u w :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,Nat.lt_trans b.2.2 a.2.2⟩

private theorem chain (P : Nat → Node q → Prop)
    (go : ∀j x, P (j+1) x → ∃y, P j y ∧ Inside g x y)
    (n : Nat) (h : P n u) :
    ∃f : Nat → Node q,
      f 0=u ∧ (∀i, i≤n → P (n-i) (f i)) ∧ (∀i j, i<j → j≤n → Inside g (f i) (f j)) := by
  induction n generalizing u with
  | zero =>
    exact ⟨fun _ => u,rfl,fun i _ => by rw [Nat.zero_sub];exact h,fun i j _ _ => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨v,k,a⟩ := go n u h
    obtain ⟨f,p,t,r⟩ := ih k
    let z : Nat → Node q := fun i => match i with
      | 0 => u
      | j+1 => f j
    refine ⟨z,rfl,?_,?_⟩
    · intro i l
      cases i with
      | zero => exact h
      | succ i => rw [Nat.succ_sub_succ_eq_sub];exact t i (by omega)
    intro i j b l
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | succ i => exact r i j (by omega) (by omega)
      | zero =>
        change Inside g u (f j)
        cases j with
        | zero => rwa [p]
        | succ j =>
          have g' := r 0 (j+1) (by omega) (by omega)
          rw [p] at g'
          exact a.trans g'

theorem shortPath (P : Nat → Node q → Prop) (base : Nat)
    (info : ∀i x, P i x → Tight g B x ∧ base≤x.span ∧ x.span≤base+B)
    (go : ∀j x, P (j+1) x → ∃y, P j y ∧ Inside g x y)
    (h : P (colors q) u) : False := by
  obtain ⟨f,_,t,r⟩ := chain P go (colors q) h
  obtain ⟨i,j,l,b,e⟩ := Rule30.Cascade.duplicate (colors q)
    (fun k => tag (f k)) (fun _ => bound _)
  obtain ⟨p,_,x⟩ := info _ _ (t i (by omega))
  obtain ⟨_,y,_⟩ := info _ _ (t j b)
  obtain ⟨k,a,z⟩ := r i j l b
  exact k.distinct p a z (by omega) e

/-- A large pure subtree has a pure subtree with prefix length
between n+1 and 2n. No bound on the original tree is required. -/
private theorem trim {u : Node q} (n : Nat) (a : 0<n)
    (h : Tight g B u) (e : u.tail=[]) (l : n<u.span) :
    ∃v, Tight g B v ∧ v.tail=[] ∧ n<v.span ∧ v.span≤2*n := by
  by_cases s : u.span≤2*n
  · exact ⟨u,h,e,l,s⟩
  rcases h.down (by omega) with ⟨v,_,_,_,z⟩|⟨v,w,_,hv,_,hw,x,y,z,f,k⟩
  · rw [e] at z; simp at z
  by_cases i : n<v.span
  · exact trim n a hv f i
  exact trim n a hw (k.trans e) (by omega)
termination_by u.span
decreasing_by all_goals omega

def power (q : Nat) := 2^(colors q)
def capacity (q : Nat) := 2*power q+colors q*power q

theorem pureBound (h : Tight g (capacity q) u) (e : u.tail=[]) : u.span≤power q := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨v,hv,v₀,lo,hi⟩ := trim _ (Nat.pow_pos (by decide)) h e l
  let P (i : Nat) (x : Node q) :=
    Tight g (capacity q) x ∧ x.tail=[] ∧ 2^i<x.span ∧ x.span≤2*power q
  refine shortPath (g:=g) (B:=capacity q) P 0 ?_ ?_ (u:=v) ⟨hv,v₀,lo,hi⟩
  · rintro i x ⟨a,_,_,z⟩
    exact ⟨a,Nat.zero_le _,by unfold capacity;omega⟩
  rintro i x ⟨a,c,b,z⟩
  rw [Nat.pow_succ] at b
  have y : 0<2^i := Nat.pow_pos (by decide)
  rcases a.down (by omega) with ⟨v,_,_,_,k⟩|⟨v,w,m,f,n,k,u',v',s,t,p⟩
  · rw [c] at k;simp at k
  by_cases j : 2^i<v.span
  · exact ⟨v,⟨f,t,j,by omega⟩,m,c.trans t.symm,by omega⟩
  exact ⟨w,⟨k,p.trans c,by omega,by omega⟩,n,p.symm,by omega⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
