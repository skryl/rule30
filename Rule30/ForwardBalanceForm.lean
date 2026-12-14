import Rule30.ForwardBalanceLevels

/-!
The same construction can start at the edge of a longer prepared
program. This allows a fresh station to be allocated beyond arbitrary
prior data, preserving every earlier trajectory.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through Edge seek found)

structure Context where
  x : Tape
  f : Nat

structure Ready (c : Context) : Prop where
  edge : Edge c.x c.f
  start : ForwardReach.Ready c.x c.f true

def Context.endAt (c : Context) (n : Nat) := c.f+2*2^n

def Context.first (c : Context) (n : Nat) :=
  seek (steps c.x (2^n)) n (c.endAt n-n)

def Context.candidate (c : Context) (n : Nat) : Place :=
  ⟨c.f,c.first n-1,2^n⟩

def Context.place (c : Context) (i : Nat) :=
  let n := c.f+12803+i
  choose (c.candidate n) (c.candidate (n+1))

variable {c : Context} {n i : Nat}

theorem Context.fresh (h : Ready c) (b : c.f+12803≤n) :
    let v := steps c.x (2^n)
    n≤c.first n ∧ c.first n+4255≤c.endAt n ∧
    v (c.first n)=true ∧ Through v c.x (c.first n-1) := by
  let v := steps c.x (2^n)
  have r := Nat.lt_two_pow_self (n:=n)
  have big : n+4255≤c.endAt n := by unfold endAt;omega
  obtain ⟨_,w,u,e⟩ := h.start
  have l := u.travel h.edge (2^n)
  have m : 2^n%16=0 := by
    rw [show n=4+(n-4) by omega,Nat.pow_add]
    exact Nat.mul_mod_right _ _
  have q : flow w (2^n)=ForwardReach.signal true := by
    rw [settled e.2.1 _ (by omega),ForwardReach.signal,wave,wave,Nat.add_mod,m]
    simp
  rw [q] at l
  have mark : v (c.endAt n-4255)=true :=
    (l.bit 4255 (by decide) (show 4255≤c.endAt n by omega)).trans (tap true).2
  obtain ⟨a,_,z,k⟩ := found v n (c.endAt n-n)
    (by rw [Nat.add_sub_of_le (by omega)];exact (h.edge.march _).bit)
  change n≤c.first n at a
  change ∀ j, n≤j → j<c.first n → v j=false at k
  refine ⟨a,?_,z,?_⟩
  · by_cases j : c.endAt n-4255<c.first n
    · exact False.elim (Bool.false_ne_true ((k _ (by omega) j).symm.trans mark))
    omega
  intro j t
  by_cases e : j<n
  · have p := cyclic c.x 0 n j e
    rw [Nat.zero_add,steps] at p
    exact p
  exact (k j (by omega) (by omega)).trans (h.edge.after _ (by omega)).symm

theorem Ready.candidate (h : Ready c) (b : c.f+12803≤n) :
    Candidate c.x (c.candidate n) := by
  obtain ⟨a,m,k,p⟩ := Context.fresh h b
  have := Nat.lt_two_pow_self (n:=n)
  unfold Context.endAt at m
  refine ⟨⟨h.start.space,?_,?_,h.start.leads⟩,?_,?_,p,?_⟩
  · change c.f+12802≤c.first n-1;omega
  · intro j t _
    exact h.edge.after j t
  · have e : 2^n=2*2^(n-1) := by
      rw [←Nat.pow_succ',show (n-1).succ=n by omega]
    change 2*(2^n/2)=2^n
    omega
  · change (c.first n-1-c.f-1)/2+1540<2^n
    omega
  · change steps c.x (2^n) (c.first n-1+1)=(!c.x (c.first n-1+1))
    rw [show c.first n-1+1=c.first n by omega,k,h.edge.after _ (by omega)]
    rfl

theorem Ready.place (h : Ready c) (i : Nat) :
    Circuit c.x (c.place i) ∧ c.f+12802+i≤(c.place i).d ∧ (c.place i).f=c.f := by
  let n := c.f+12803+i
  have a := h.candidate (show c.f+12803≤n by unfold n;omega)
  have b := h.candidate (show c.f+12803≤n+1 by unfold n;omega)
  obtain ⟨p,r⟩ := a.pick b (by
    change 2^(n+1)=2^n+2^n
    rw [Nat.pow_succ,Nat.mul_two])
  refine ⟨p,Nat.le_trans ?_ r,?_⟩
  · have := (Context.fresh h (show c.f+12803≤n by unfold n;omega)).1
    change c.f+12802+i≤c.first n-1
    unfold n at *
    omega
  unfold Context.place
  dsimp only
  unfold choose
  split <;> rfl

def origin (y : Bool) : Context := ⟨program y true,37⟩

theorem initial (y : Bool) : Ready (origin y) :=
  ⟨program_edge y true,program_ready y true⟩

end Rule30.ForwardBalance
