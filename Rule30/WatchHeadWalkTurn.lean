import Rule30.WatchHeadWalk

/-!
Each operation chooses a bank and adds or subtracts one. At all
other positions both banks survive, with no restriction on their
contents. The two bits of each slot have a common index.
-/
namespace Rule30.HeadWalk

def upper (q : Nat) := decide (4≤q%8)

def pick (mode : Bool) (q : Nat) :=
  if q%4=0 then upper q ^^ mode else
  if q%4=1 then mode else upper q

def raise (mode : Bool) (q : Nat) :=
  if q%4=0 then !(upper q && mode) else
  if q%4=1 then upper q && mode else !upper q

def lane (m : Layout) (k q : Nat) := pick (m k) q ^^ owner k

structure Change (m : Layout) (n k : Nat) (b up : Bool) : Prop where
  old : record m n k b=(!up)
  fresh : record m (n+1) k b=up
  retained : ∀ j c, j≠k ∨ c≠b → record m (n+1) j c=record m n j c
  step : if up then amount m (n+1) b=amount m n b+1 else amount m n b=amount m (n+1) b+1
  same : amount m (n+1) (!b)=amount m n (!b)

variable {m : Layout} {n k q : Nat} {b up : Bool}

theorem act (mode : Bool) (a : q%4<3) :
    path mode q (pick mode q)=(!raise mode q) ∧
    path mode (q+1) (pick mode q)=raise mode q ∧
    path mode (q+1) (!pick mode q)=path mode q (!pick mode q) := by
  have t : ∀ f : Bool, ∀ d : Fin 8, d.val%4<3 →
      path f d.val (pick f d.val)=(!raise f d.val) ∧
      path f (d.val+1) (pick f d.val)=raise f d.val ∧
      path f (d.val+1) (!pick f d.val)=path f d.val (!pick f d.val) := by
    decide +kernel
  have e := t mode ⟨q%8,by omega⟩ (by dsimp;omega)
  simp only [path,pick,raise,upper,show q%8%4=q%4 by omega,
    show (q%8+1)%8=(q+1)%8 by omega,Nat.mod_mod] at *
  exact e

theorem revise (m : Layout) (e : n+1=2^(2*k)*(q+1)) (a : q%4<3) :
    Change m n k (lane m k q) (raise (m k) q) := by
  obtain ⟨l,r⟩ := digits e
  let b := lane m k q
  let u := raise (m k) q
  obtain ⟨h,g,p⟩ := act (m k) a
  have x : (b ^^ owner k)=pick (m k) q := by
    unfold b lane
    cases pick (m k) q <;> cases owner k <;> decide
  have y : ((!b) ^^ owner k)=(!pick (m k) q) := by
    rw [←x];cases b <;> cases owner k <;> decide
  have old : record m n k b=(!u) := by
    rw [record,bit,l,Nat.zero_add,cell,x];exact h
  have fresh : record m (n+1) k b=u := by
    rw [record,bit,r,Nat.zero_add,cell,x];exact g
  have keep : record m (n+1) k (!b)=record m n k (!b) := by
    rw [record,record,bit,bit,l,r,Nat.zero_add,cell,cell,y];exact p
  refine ⟨old,fresh,?_,?_,?_⟩
  · intro j c z
    by_cases d : j=k
    · have f : c=(!b) := by
        have h' : c≠b := z.resolve_left (by omega)
        exact (show ∀ x y : Bool,x≠y → x=(!y) by decide) _ _ h'
      rw [d,f];exact keep
    exact (preserve m 0 e a c).1 j d
  · have v := (preserve m 0 e a b).2
    change amount m (n+1) b + (record m n k b).toNat =
      amount m n b + (record m (n+1) k b).toNat at v
    rw [old,fresh] at v
    change if u then amount m (n+1) b=amount m n b+1 else amount m n b=amount m (n+1) b+1
    have law : ∀ (z : Bool) (s t : Nat),s+(!z).toNat=t+z.toNat →
        if z then s=t+1 else t=s+1 := by
      intro z s t w
      cases z <;> simp at * <;> omega
    exact law _ _ _ v
  have v := (preserve m 0 e a (!b)).2
  change amount m (n+1) (!b) + (record m n k (!b)).toNat =
    amount m n (!b) + (record m (n+1) k (!b)).toNat at v
  rw [keep] at v
  exact Nat.add_right_cancel v

theorem locate (n : Nat) : ∃ k q,n+1=2^(2*k)*(q+1) ∧ q%4<3 := by
  obtain ⟨i,h,e⟩ := Ruler.decompose (n+1) (by omega)
  by_cases a : i%2=0
  · exact ⟨i/2,2*h,by rw [show 2*(i/2)=i by omega,e],by omega⟩
  refine ⟨i/2,4*h+1,?_,by omega⟩
  rw [show i=2*(i/2)+1 by omega] at e
  rw [e,Nat.pow_succ,Nat.mul_assoc]
  congr 1
  omega

theorem update (m : Layout) (n : Nat) : ∃ k b u,Change m n k b u := by
  obtain ⟨k,q,e,a⟩ := locate n
  exact ⟨k,_,_,revise m e a⟩

end Rule30.HeadWalk
