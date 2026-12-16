import Rule30.PentaTollEyeSweep

/-! Match the growing prefix from the end of each Triad pass.
The next cut must be later because the next generation is
nonempty. Neither a clock nor a generation delimiter is supplied. -/
namespace Rule30.Penta.Toll.Eye
set_option Elab.async false
variable {Q : Type} {u : Station.Driver Q} {x : Row}

structure Round (u : Station.Driver Q) (x : Row) (k j n : Nat) : Prop where
  lower : k≤j
  advances : 0<n
  total : Matched u x (u.D*j) (j+n)
  busy : Busy u.p (phase u x j) (received u x j n)
  agrees : ∀t,Triad.output u.p u.s (k+t)=Triad.trace u.p (phase u x j) (received u x j n) t
  early : ∀i,i<j → u.eyeFlag x i=true → ∃m,m<k ∧ Triad.output u.p u.s m=true

theorem Ordered.start (o : Ordered u x) : ∃n,Round u x 0 0 n := by
  obtain ⟨n,g⟩ := o 0
  have r : received u x 0 n=Triad.beginAt u.s := by
    rw [Matched,show sentOut u x 0 0=[] from rfl,List.append_nil] at g
    exact g
  refine ⟨n,?_,?_,?_,?_,?_,?_⟩
  · omega
  · apply Nat.pos_of_ne_zero
    intro l
    rw [l] at r
    exact begins _ r.symm
  · rwa [Nat.mul_zero,Nat.zero_add]
  · rw [r]
    exact occupied _ _
  · intro t;rw [r,Nat.zero_add];rfl
  intro i l
  omega

variable {k j n : Nat}

theorem Round.traced (a : Round u x k j n) (e : u.fits x) :
    Triad.output u.p u.s k=true ↔ hearing u x j n := by
  have b := a.agrees 0
  rw [Nat.add_zero] at b
  rw [b,Triad.trace]
  exact (sweep u e j n).2.2

theorem Round.next (a : Round u x k j n) (e : u.fits x) (o : Ordered u x) :
    ∃m,Round u x (k+1) (j+n) m := by
  obtain ⟨b,c,_⟩ := sweep u e j n
  obtain ⟨t,s⟩ := o (u.D*(j+n))
  obtain ⟨m,l,r,d⟩ := nextMatch u a.total s c.symm a.busy.next.current
  have g := a.busy.next
  rw [b] at g
  refine ⟨m,?_,l,?_,?_,?_,?_⟩
  · have := a.lower
    have := a.advances
    omega
  ·
    rwa [←r]
  · rw [d]
    exact g
  · intro i
    rw [show k+1+i=k+(i+1) by omega,a.agrees,Triad.trace,d]
    rw [b]
  intro i r f
  by_cases v : i<j
  · obtain ⟨s,p,t'⟩ := a.early i v f
    exact ⟨s,by omega,t'⟩
  exact ⟨k,by omega,(a.traced e).mpr ⟨i,by omega,r,f⟩⟩

theorem Ordered.round (o : Ordered u x) (e : u.fits x) (k : Nat) : ∃j n,Round u x k j n := by
  induction k with
  | zero => exact ⟨0,o.start⟩
  | succ k ih =>
    obtain ⟨j,n,a⟩ := ih
    exact ⟨j+n,a.next e o⟩

end Rule30.Penta.Toll.Eye
