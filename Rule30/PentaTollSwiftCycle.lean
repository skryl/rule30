import Rule30.PentaTollSwiftFlow

/-! Reading exactly one generation determines the next cut.
The ordered stream condition is one-way. Nonemptiness of the
source forces reverse coverage and excludes starvation. -/
namespace Rule30.Penta.Toll.Swift.Flow
open Eye (Busy occupied begins)
set_option Elab.async false
variable {Q : Type} {f : Flow Q}

structure Cycle (f : Flow Q) (k j n : Nat) : Prop where
  lower : k≤j
  advances : 0<n
  total : f.Cut (f.width*j) (j+n)
  busy : Busy f.p (f.phase j) (f.got j n)
  agrees : ∀t,Triad.output f.p f.s (k+t)=Triad.trace f.p (f.phase j) (f.got j n) t
  early : ∀i,i<j → f.report i=true → ∃m,m<k ∧ Triad.output f.p f.s m=true

theorem Ordered.start (o : f.Ordered) (e : f.Consistent) : ∃n,f.Cycle 0 0 n := by
  obtain ⟨n,g⟩ := o 0
  have r : f.got 0 n=Triad.beginAt f.s := by
    rw [Cut,show f.gave 0 0=[] from rfl,List.append_nil] at g
    exact g
  refine ⟨n,?_,?_,?_,?_,?_,?_⟩
  · omega
  · apply Nat.pos_of_ne_zero
    intro l
    rw [l] at r
    exact begins _ r.symm
  · rwa [Nat.mul_zero,Nat.zero_add]
  · rw [r,e.zero]
    exact occupied _ _
  · intro t;rw [r,e.zero,Nat.zero_add];rfl
  intro i l
  omega

variable {k j n : Nat}

theorem Cycle.traced (a : f.Cycle k j n) (e : f.Consistent) :
    Triad.output f.p f.s k=true ↔ f.hears j n := by
  have b := a.agrees 0
  rw [Nat.add_zero] at b
  rw [b,Triad.trace]
  exact (e.sweep j n).2.2

theorem Cycle.extend (a : f.Cycle k j n) (e : f.Consistent) (o : f.Ordered) :
    ∃m,0<m ∧ f.Cut (f.width*(j+n)) (j+n+m) ∧
      f.got (j+n) m=(Triad.read f.p (f.phase j) (f.got j n)).out := by
  obtain ⟨t,s⟩ := o (f.width*(j+n))
  have d := s
  have r := a.total
  unfold Cut at d r
  rw [Nat.mul_add,gave,Eye.merge,Nat.zero_add,←gave,←List.append_assoc,←r,←(e.sweep j n).2.1] at d
  have l : j+n<t := by
    apply Decidable.byContradiction
    intro b
    have z : (f.got 0 t).length≤(f.got 0 (j+n)).length :=
      Eye.grow f.input f.incoming (j:=t) (n:=j+n) (by omega)
    rw [d,List.length_append] at z
    have := List.length_pos_iff.mpr a.busy.next.current
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  rw [got,Eye.merge,Nat.zero_add] at d
  exact ⟨m,by omega,s,List.append_cancel_left d⟩

theorem Cycle.next (a : f.Cycle k j n) (e : f.Consistent) (o : f.Ordered) :
    ∃m,f.Cycle (k+1) (j+n) m := by
  obtain ⟨b,_,_⟩ := e.sweep j n
  obtain ⟨m,l,r,d⟩ := a.extend e o
  have g := a.busy.next
  rw [b] at g
  refine ⟨m,?_,l,r,?_,?_,?_⟩
  · have := a.lower
    have := a.advances
    omega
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

theorem Ordered.cycle (o : f.Ordered) (e : f.Consistent) (k : Nat) : ∃j n,f.Cycle k j n := by
  induction k with
  | zero => exact ⟨0,o.start e⟩
  | succ k ih =>
    obtain ⟨j,n,a⟩ := ih
    exact ⟨j+n,a.next e o⟩

variable (o : f.Ordered) (e : f.Consistent)
include o e

theorem Ordered.sound (i : Nat) (a : f.report i=true) :
    ∃k,Triad.output f.p f.s k=true := by
  obtain ⟨j,n,g⟩ := o.cycle e (i+1)
  obtain ⟨k,_,r⟩ := g.early i g.lower a
  exact ⟨k,r⟩

theorem Ordered.detected (k : Nat) (a : Triad.output f.p f.s k=true) :
    ∃i,k≤i ∧ f.report i=true := by
  obtain ⟨j,n,g⟩ := o.cycle e k
  obtain ⟨i,l,_,h⟩ := (g.traced e).mp a
  exact ⟨i,Nat.le_trans g.lower l,h⟩

theorem Ordered.accepted :
    (∃i,f.report i=true) ↔ ∃k,Triad.output f.p f.s k=true := by
  constructor
  · rintro ⟨i,a⟩;exact o.sound e i a
  rintro ⟨k,a⟩
  obtain ⟨t,_,h⟩ := o.detected e k a
  exact ⟨t,h⟩

theorem Ordered.repeated :
    (∀n,∃i,n≤i ∧ f.report i=true) ↔ ∃k,Triad.output f.p f.s k=true := by
  constructor
  · intro g
    obtain ⟨i,_,h⟩ := g 0
    exact o.sound e i h
  intro a n
  obtain ⟨k,b⟩ := Triad.complete ((Triad.correct _ _).mp a)
  obtain ⟨i,l,h⟩ := o.detected e (k+n) (b _ (by omega))
  exact ⟨i,by omega,h⟩

theorem Ordered.reverse (i : Nat) :
    ∃k,(f.got 0 i).IsPrefix (Triad.beginAt f.s ++ f.gave 0 k) := by
  obtain ⟨j,n,g⟩ := o.cycle e i
  refine ⟨f.width*j,?_⟩
  have b := g.total
  unfold Cut at b
  rw [←b]
  have := g.lower
  obtain ⟨d,a⟩ := Nat.exists_eq_add_of_le (show i≤j+n by omega)
  rw [a,got,Eye.merge]
  exact ⟨_,rfl⟩

end Rule30.Penta.Toll.Swift.Flow
