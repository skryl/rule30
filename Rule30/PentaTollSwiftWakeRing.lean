import Rule30.PentaTollSwiftWakeBellVisible

/-!
Index the actual clock rounds that double. The first one has
width 5 before doubling, the next width 10, and so on through
every power of two. The indices are mathematical labels. The
stationary detector does not need them.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 1950000

def Rank (x : Row) (c : State) (i k : Nat) :=
  (c.rounds x k).width=5*2^i ∧ parity (c.rounds x k).output=true

structure Bank (x : Row) (c : State) where
  live : Dynamic x c
  pick : Nat → Nat
  rank : ∀ i,Rank x c i (pick i)

variable {x : Row} {c : State}

theorem seek (x : Row) (c : State) (m d : Nat)
    (r : parity (c.rounds x (m+d)).output=true) :
    ∃ k,m≤k ∧ (c.rounds x k).width=(c.rounds x m).width ∧
      parity (c.rounds x k).output=true := by
  induction d generalizing m with
  | zero => exact ⟨m,by omega,rfl,r⟩
  | succ d ih =>
    by_cases z : parity (c.rounds x m).output=true
    · exact ⟨m,by omega,rfl,z⟩
    rw [show m+(d+1)=m+1+d by omega] at r
    obtain ⟨k,l,u,v⟩ := ih _ r
    have g : (c.rounds x (m+1)).width=(c.rounds x m).width := by
      change size ((c.rounds x m).output)=_
      rw [size,if_neg z]
    exact ⟨k,by omega,u.trans g,v⟩

theorem more (g : Dynamic x c) (m : Nat) :
    ∃ k,m≤k ∧ (c.rounds x k).width=(c.rounds x m).width ∧
      parity (c.rounds x k).output=true := by
  obtain ⟨k,l,_,p,_⟩ := g.2.2 m 0
  exact seek x c m (k-m) (by rwa [Nat.add_sub_of_le l])

theorem existsRank (g : Dynamic x c) (w : c.width=5) (i : Nat) :
    ∃ k,Rank x c i k := by
  induction i with
  | zero =>
    obtain ⟨k,_,u,p⟩ := more g 0
    exact ⟨k,u.trans w,p⟩
  | succ i ih =>
    obtain ⟨k,u,p⟩ := ih
    obtain ⟨m,_,f,q⟩ := more g (k+1)
    refine ⟨m,f.trans ?_,q⟩
    change size ((c.rounds x k).output)=_
    rw [size,if_pos p,u,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem bank (g : Dynamic x c) (w : c.width=5) : Nonempty (Bank x c) := by
  have f := existsRank g w
  exact ⟨⟨g,fun i => Classical.choose (f i),fun i => Classical.choose_spec (f i)⟩⟩

theorem later {i j : Nat} (x : Row) (c : State) (l : i≤j) :
    let p := c.rounds x i
    let q := c.rounds x j
    p.width≤q.width ∧ p.tick≤q.tick ∧ p.site+↑(j-i:Nat)≤q.site := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction d with
  | zero => simp
  | succ d ih =>
    let p := c.rounds x i
    let q := c.rounds x (i+d)
    change p.width≤q.width ∧ p.tick≤q.tick ∧ p.site+↑(i+d-i:Nat)≤q.site at ih
    change p.width≤size q.output ∧ p.tick≤q.tick+q.len*q.width ∧
      p.site+↑(i+(d+1)-i:Nat)≤q.site+↑q.len+1
    rw [size]
    split <;> omega

noncomputable def Bank.cell (b : Bank x c) (i : Nat) := c.rounds x (b.pick i+1)

theorem Bank.exact (b : Bank x c) (i : Nat) : Exact x (b.cell i) :=
  b.live.1 _

theorem Bank.width (b : Bank x c) (i : Nat) : (b.cell i).width=5*2^(i+1) := by
  obtain ⟨h,p⟩ := b.rank i
  change size ((c.rounds x (b.pick i)).output)=_
  rw [size,if_pos p,h,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem Bank.ordered (b : Bank x c) {i j : Nat} (l : i<j) :
    b.pick i<b.pick j ∧ (b.cell i).site<(b.cell j).site ∧
    (b.cell i).tick≤(b.cell j).tick := by
  have p : b.pick i<b.pick j := by
    apply Nat.lt_of_not_ge
    intro u
    have z := (later x c u).1
    rw [(b.rank i).1,(b.rank j).1] at z
    have a := Nat.pow_le_pow_right (show (2:Nat)>0 by decide) (show i+1≤j by omega)
    rw [Nat.pow_succ] at a
    have := Nat.two_pow_pos i
    omega
  obtain ⟨_,q,a⟩ := later x c (show b.pick i+1≤b.pick j+1 by omega)
  exact ⟨p,by unfold Bank.cell;omega,q⟩

theorem Bank.contact (b : Bank x c) (i : Nat) (station : Int) :
    Contact x station (b.cell i).site (b.cell i).tick (5*2^i) := by
  have v := Bell.trigger (b.live.1 (b.pick i)).1 (b.rank i).2 station
  rw [(b.rank i).1] at v
  exact v

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
