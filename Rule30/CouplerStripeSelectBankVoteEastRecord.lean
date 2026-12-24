import Rule30.CouplerStripeSelectBankVoteEastPath

/-! Doubling dates are exactly the successive records
of the physical marker at clock returns. The comparison window
for a clock return depends on the input length. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Record (x : Row) (s k : Nat) (a : Bool) :=
  Visit x s k a ∧ ∀t r b,t<s → Visit x t r b → Depth.spot k a<Depth.spot r b

variable {x : Row} {j k r m n p s : Nat} {a b : Bool}

theorem factor (n : Nat) (l : 0<n) : ∃m u : Nat,n=2^m*(2*u+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : n%2=1
    · exact ⟨0,n/2,by simp;omega⟩
    obtain ⟨m,u,e⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨m+1,u,?_⟩
    rw [Nat.pow_succ,Nat.mul_right_comm,←e]
    omega

theorem split (f : Scale x p) (u : Clock x s) :
    ∃m d : Nat,s=pulse p m*(2*d+1) ∧ pulse p m≤s := by
  obtain ⟨v,l,rfl⟩ := (exactClock f s).mp u
  obtain ⟨m,d,e⟩ := factor _ l
  have z : p*v=pulse p m*(2*d+1) := by rw [e,pulse,Nat.mul_assoc]
  refine ⟨m,d,z,?_⟩
  rw [z,Nat.mul_succ]
  omega

theorem odd (h : Seed x j) (u : Visit x s k a) (d : Nat) :
    Visit x (s*(2*d+1)) k a := by
  have c := (prefixCycle h u).double
  have e : Shared (Depth.spot k a) (right x (s*(2*d+1))) (right x s) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,Switch.Register.add]
    exact (c.times d).after s
  have z := u.gap
  refine ⟨multiple u.tick _ (by omega),u.size,z.size,(e _ (Int.le_refl _)).trans z.mark,
    fun i l v => (e i (by omega)).trans (z.clear _ l v),?_⟩
  intro l
  have := u.size
  omega

theorem deeper (h : Seed x j) (f : Scale x p) (l : n<m)
    (u : Visit x (pulse p n) r b) (v : Visit x (pulse p m) k a) :
    Depth.spot k a<Depth.spot r b := by
  induction m generalizing k a with
  | zero => omega
  | succ m ih =>
    rw [twice] at v
    by_cases z : n=m
    · subst m
      exact earlier h u v
    obtain ⟨i,c,g⟩ := visit h (atTime f.clock m)
    exact Int.lt_trans (earlier h g v) (ih (by omega) g)

theorem exactRecord (h : Seed x j) (f : Scale x p) (v : Visit x s k a) :
    Record x s k a ↔ ∃m,s=pulse p m := by
  constructor
  · intro y
    obtain ⟨m,d,e,l⟩ := split f v.tick
    obtain ⟨r,b,u⟩ := visit h (atTime f.clock m)
    have w := odd h u d
    rw [←e] at w
    obtain ⟨rfl,rfl⟩ := fixed h w v
    by_cases b : pulse p m<s
    · have := y.2 _ _ _ b u
      omega
    exact ⟨m,by omega⟩
  rintro ⟨m,rfl⟩
  refine ⟨v,?_⟩
  intro t r b l g
  obtain ⟨n,d,e,z⟩ := split f g.tick
  obtain ⟨i,c,u⟩ := visit h (atTime f.clock n)
  have w := odd h u d
  rw [←e] at w
  obtain ⟨rfl,rfl⟩ := fixed h w g
  have q : n<m := by
    by_cases y : m≤n
    · have b : pulse p m≤pulse p n :=
        Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) y)
      omega
    omega
  exact deeper h f q u v

end Rule30.WriteChain.Select.Bank.Vote.East
