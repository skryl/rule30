import Rule30.TwoSixValveArchiveLoop

/-!
The raw alarm is seen on exactly the last round, after one
physical Y-to-X transfer for every natural-number value down
to zero. The observer never receives the number of rounds.
-/
namespace Rule30.Two.Six.Valve.Archive.Loop
open Ray.Field (Board Calibrated)
open Dual (Dispatch)
variable {s : Board} {u v w x : Slot} {n y : Nat}

theorem Round.unique (h : Calibrated s) (r : Head s) (g : Ready s u y)
    (e : Round s u v) (a : Round s u w) : v=w := by
  obtain ⟨p,k,q,d,f,t,z⟩ := e
  obtain ⟨p',k',q',d',f',t',z'⟩ := a
  rw [←d.unique d'] at f' t' z'
  have i := (State.next (u.head h r) g d).1
  rw [raise] at i
  obtain ⟨rfl,rfl⟩ := f.unique (u.good h) g i (State.earlier g d) f'
  have m := t.unique t'
  cases v;cases w
  simp only [Slot.mk.injEq] at *
  exact ⟨z.trans z'.symm,m⟩

theorem Again.unique (e : Again s v u) (a : Again s v w) : u=w := by
  have l := e.2.1.unique a.2.1
  have b := e.2.2.trans a.2.2.symm
  cases u;cases w
  rw [Slot.mk.injEq]
  exact ⟨b,l⟩

theorem exists_again (h : Calibrated s) (r : Head s) (g : Ready s u (y+1))
    (e : Round s u v) : ∃ w, Again s v w := by
  obtain ⟨f,a,_⟩ := e.result h r g
  obtain ⟨w,t,_⟩ := f.step (v.head h r) table
  exact ⟨⟨v.base,w⟩,a,t,rfl⟩

theorem progressed (h : Calibrated s) (r : Head s) (g : Ready s u y)
    (e : Round s u v) (a : Again s v w) :
    0<y ∧ Ready s w (y-1) ∧ u.now<v.now ∧ v.now<w.now := by
  obtain ⟨f,b,l⟩ := e.result h r g
  have t := f.later a.2.1
  have k := (f.next (v.head h r) a.2.1).1
  cases y with
  | zero => exact False.elim (Bool.noConfusion (Track.Output.unique b a.1))
  | succ y =>
    rw [lower] at k
    have j : w.row s=v.row s := by rw [Slot.row,Slot.row,a.2.2]
    refine ⟨by omega,by rw [Ready,j];exact k,l,?_⟩
    rw [Slot.now,Slot.now,a.2.2]
    omega

theorem Run.valid (h : Calibrated s) (r : Head s) (g : Ready s u y) (e : Run s u n v) :
    n≤y ∧ Ready s v (y-n) ∧ u.now+2*n≤v.now := by
  induction e with
  | start => exact ⟨Nat.zero_le _,g,by omega⟩
  | next _ f x ih =>
    obtain ⟨a,b,t,l⟩ := progressed h r ih.2.1 f x
    exact ⟨by omega,by rw [←Nat.sub_sub];exact b,by omega⟩

theorem Run.unique (h : Calibrated s) (r : Head s) (g : Ready s u y)
    (e : Run s u n v) (a : Run s u n w) : v=w := by
  induction e generalizing w with
  | start => cases a;rfl
  | next z f x ih =>
    cases a with
    | next z' f' x' =>
      rw [←ih z'] at f'
      rw [←f.unique h r (z.valid h r g).2.1 f'] at x'
      exact x.unique x'

theorem exists_run (h : Calibrated s) (r : Head s) (g : Ready s u y) (l : n≤y) :
    ∃ v, Run s u n v := by
  induction n with
  | zero => exact ⟨_,.start⟩
  | succ n ih =>
    obtain ⟨v,e⟩ := ih (by omega)
    have b := (e.valid h r g).2.1
    obtain ⟨w,t⟩ := round h r b
    rw [show y-n=y-(n+1)+1 by omega] at b
    obtain ⟨x,a⟩ := exists_again h r b t
    exact ⟨x,e.next t a⟩

theorem exact (h : Calibrated s) (r : Head s) (g : Ready s u y) (n : Nat) :
    Hit s u n ↔ n=y := by
  constructor
  · rintro ⟨_,_,e,f,x⟩
    obtain ⟨l,p,_⟩ := e.valid h r g
    have b := (f.result h r p).2.1
    have k := Track.Output.unique b x
    rw [decide_eq_true_eq] at k
    omega
  rintro rfl
  obtain ⟨v,e⟩ := exists_run h r g (Nat.le_refl _)
  have b := (e.valid h r g).2.1
  obtain ⟨w,t⟩ := round h r b
  have a := (t.result h r b).2.1
  rw [Nat.sub_self] at a
  exact ⟨v,w,e,t,a⟩

end Rule30.Two.Six.Valve.Archive.Loop
