import Rule30.PentaTwin

/-! Protected reports at all symbolic dates, including every
subsequent revisit after a halt. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program state)
variable {Q α : Type} {p : Program Q} {s : Two.Config Q} {h : Nat}

inductive AtCycle (c : Controller α) (u : List α) : Nat → List α → Prop where
  | initial : AtCycle c u 0 u
  | next {j v w} (prev : AtCycle c u j v) (step : Cycle c v w) :
      AtCycle c u (j+1) w

variable {c : Controller α} {u v w : List α} {k : Nat}

theorem AtCycle.unique (e : Legal c) (f : AtCycle c u k v) (g : AtCycle c u k w) :
    v=w := by
  induction f generalizing w with
  | initial => cases g;rfl
  | next prev step ih =>
    cases g with
    | next h l => exact Cycle.congr e step l (ih h)

theorem AtCycle.reaches (f : AtCycle c u k v) : Reaches c u v := by
  induction f with
  | initial => exact .refl _
  | next _ step ih => exact ih.trans (Reaches.one step)

theorem AtCycle.later (f : AtCycle c u k v) (g : Reaches c v w) :
    ∃ j, AtCycle c u j w := by
  induction g generalizing k with
  | refl => exact ⟨k,f⟩
  | step a _ ih => exact ih (.next f a)

theorem protectedTail {v w : Word Q} (g : Global (controller p) h v w) : alarm ∉ v.dropLast := by
  obtain ⟨a,b,_,_,_,_,e,_,_,x,y,_,_,rfl,_⟩ := g
  rw [List.dropLast_concat]
  intro r
  rcases List.mem_append.mp r with m|m
  · have : true = false := (x.flags m).2
    contradiction
  · have : true = false := (y.flags m).2
    contradiction

theorem checkpoint {u : Word Q} (r : Ready p s h u) (n : Nat) :
    ∃ w, AtCycle (controller p) u (2*n) w ∧ Ready p (state p s n) (4^n*h) w := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact ⟨u,.initial,r⟩
  | succ n ih =>
    obtain ⟨v,a,b⟩ := ih
    obtain ⟨_,w,x,y,t,_,_⟩ := b.step
    rw [Nat.mul_succ,Counter.state_next,Nat.pow_succ,Nat.mul_comm (4^n),Nat.mul_assoc]
    exact ⟨w,.next (.next a x.cycle) y.cycle,t⟩

theorem inspect {u : Word Q} (r : Ready p s h u) (n : Nat) :
    ∃ v, AtCycle (controller p) u (2*n+1) v ∧ v.length=4*(4^n*h) ∧
      alarm ∉ v.dropLast ∧ (v.getLast?=some alarm ↔ Two.stopped p (state p s n)) ∧
      (alarm ∈ v ↔ Two.stopped p (state p s n)) := by
  obtain ⟨_,a,b⟩ := checkpoint r n
  obtain ⟨v,_,x,y,_,z,m⟩ := b.step
  refine ⟨v,.next a x.cycle,?_,protectedTail y,z,m⟩
  obtain ⟨a,b,_,_,_,_,_,ha,hb,_,_,_,_,rfl,_⟩ := y
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem forever {u : Word Q} (r : Ready p s h u) (k : Nat) :
    ∃ w, AtCycle (controller p) u k w := by
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · obtain ⟨w,z,_⟩ := checkpoint r (k/2)
    rw [show 2*(k/2) = k by omega] at z
    exact ⟨w,z⟩
  obtain ⟨w,z,_⟩ := inspect r (k/2)
  rw [show 2*(k/2)+1 = k by omega] at z
  exact ⟨w,z⟩

theorem every {u v : Word Q} (r : Ready p s h u) (f : AtCycle (controller p) u k v) :
    v.length=2^k*(2*h) ∧ alarm ∉ v.dropLast ∧
      (v.getLast?=some alarm ↔ alarm ∈ v) ∧
      (alarm ∈ v ↔ k%2=1 ∧ Two.stopped p (state p s (k/2))) := by
  let n := k/2
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · obtain ⟨w,z,g⟩ := checkpoint r n
    have a : k = 2*n := by unfold n;omega
    rw [←a] at z
    have j := AtCycle.unique (legal p) z f
    subst w
    have x : v.getLast? ≠ some alarm := by
      intro d
      obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp d
      exact g.quiet (by simp)
    have y : alarm ∉ v.dropLast := fun m => g.quiet ((List.dropLast_sublist v).subset m)
    refine ⟨?_,y,iff_of_false x g.quiet,iff_of_false g.quiet (by omega)⟩
    rw [a,Nat.pow_mul,g.width,show (2:Nat)^2=4 by rfl]
    ac_rfl
  obtain ⟨w,z,l,b,d,m⟩ := inspect r n
  have a : k = 2*n+1 := by unfold n;omega
  rw [←a] at z
  have j := AtCycle.unique (legal p) z f
  subst w
  refine ⟨?_,b,d.trans m.symm,by simpa only [e,true_and] using m⟩
  rw [a,Nat.pow_succ,Nat.pow_mul,l,show (2:Nat)^2=4 by rfl]
  rw [show 4*(4^n*h)=2*2*(4^n*h) by rfl]
  ac_rfl

theorem correct {u : Word Q} (r : Ready p s h u) :
    (∃ v, Reaches (controller p) u v ∧ alarm ∈ v) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨v,k,a⟩
    obtain ⟨j,g⟩ := AtCycle.later .initial k
    exact ⟨j/2,((every r g).2.2.2.mp a).2⟩
  rintro ⟨n,z⟩
  obtain ⟨v,k,_,_,_,g⟩ := inspect r n
  exact ⟨v,k.reaches,g.mpr z⟩

end Rule30.Penta.Twin
