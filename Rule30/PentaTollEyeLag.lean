import Rule30.PentaTollEyeCounter

/-! On the growing input any finite delay and any finite
queue bound are exceeded arbitrarily late. -/
namespace Rule30.Penta.Toll.Eye
set_option Elab.async false
variable {Q : Type} {u : Station.Driver Q} {x : Row}

theorem capacity {α : Type} (a : Nat → α) (w : Nat → Bool) (j n : Nat) :
    (record a w j n).length≤n := by
  induction n generalizing j with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have g := ih (j+1)
    rw [record,Pitch.slide,names]
    split
    · exact Nat.succ_le_succ g
    exact Nat.le_succ_of_le g

theorem Ordered.lag (o : Ordered u x) (e : u.fits x) (h : Grows u) (t d : Nat) :
    ∃j,t≤j ∧
      (received u x 0 (j+d)).length <
        (Triad.beginAt u.s ++ sentOut u x 0 (u.D*j)).length := by
  obtain ⟨j,l,a⟩ := o.unbounded e h (t+d)
  unfold Eye.backlog received at a
  refine ⟨j,by omega,?_⟩
  rw [received,merge,List.length_append,List.length_append,Nat.zero_add]
  have := capacity u.label (u.contacts x) j d
  omega

theorem Ordered.longRead (o : Ordered u x) (e : u.fits x) (h : Grows u) (k : Nat) :
    ∃s : Two.Config Q, ∃j n a m,k≤j ∧ k≤n ∧ k≤a ∧ k≤m ∧
      received u x j n=Triad.beginAt s ∧ sentOut u x a m=Triad.beginAt s := by
  obtain ⟨v,l,g⟩ := h (2*k+1)
  let s := iterateSource (Two.step u.p) u.s v
  have mass := Nat.le_trans (Nat.le_add_right _ _) (massBound s)
  have r := Nat.lt_two_pow_self (n:=s.x)
  change 2*k+1≤s.x at g
  have huge : k≤(Triad.beginAt s).length := by omega
  obtain ⟨i,b,c⟩ := instructionAt u.p u.s v
  obtain ⟨j,n,w,y,_⟩ := o.backlog e i
  rw [c] at y
  change received u x j n=Triad.beginAt s at y
  have f : (Triad.beginAt s).length≤n := y ▸ capacity u.label (u.contacts x) j n
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨z,m,d,t⟩ := o.history e i
    have h' := t 1
    rw [c,generation,generation,(sweep u e z m).2.1] at h'
    have y' : sentOut u x (u.D*z) (u.D*m)=Triad.beginAt s := h'.symm
    have f' : (Triad.beginAt s).length≤u.D*m := y' ▸ capacity u.label (lamp x) (u.D*z) (u.D*m)
    have := d.lower
    have := Nat.le_mul_of_pos_left z u.pos
    exact ⟨s,j,n,_,_,by omega,by omega,by omega,by omega,y,y'⟩

end Rule30.Penta.Toll.Eye
