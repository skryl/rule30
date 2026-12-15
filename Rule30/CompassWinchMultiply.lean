import Rule30.CompassWinchRestore

/-!
An expansion consumes seven times the current scale. The inbound marker
moves one seventh of a unit per tick, the outbound marker eight sevenths.
A first-tick transfer takes one unit from the lag and gives it to the
other lag marker. Reaching the origin after that move selects the last
cycle. This returns the lag intact with the roles exchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Trestle (period)
open Queue (budget)
open Trident (Bank)
open ForwardLocal (Steps)

/-- Finish on the inbound origin. Two ticks are reserved for the transfer
and undoing the first outbound increment. The three other walkers have
time to reset while this walker is still returning. -/
def Finish (d E h t : Nat) (v : Bank) :=
  Home (7*(E:Int)) t ∧ ∃ i, Reset d h i v ∧ 2+i≤t

/-- The first move changes lag positions (l+1,r) to (l,r+1).
A zero on the first walker then selects the final leg. -/
inductive Pump (d : Nat) : Nat → Nat → Nat → Nat → Bank → Prop
  | last {E r t v} : Finish d E (r+1) t v → Pump d E 1 r t v
  | next {E l r t E' u : Nat} {v} : l≠0 → Home (7*(E:Int)) t →
      Steps 8 0 t (7*(E':Int)) → Pump d E' l (r+1) u v → Pump d E (l+1) r (t+u) v

/-- At most one survivor needs just one expansion. -/
def Expand (d j E h t : Nat) (v : Bank) :=
  if j=2 then Pump d E h 0 t v else Finish d E h t v

variable {d i j k h l r t u E : Nat} {v w : Bank}

theorem Finish.unique (a : Finish d E h t v) (b : Finish d E h u w) : t=u ∧ v=w := by
  obtain ⟨x,_,g,_⟩ := a
  obtain ⟨y,_,f,_⟩ := b
  exact ⟨x.unique y,(g.unique f).2⟩

private theorem marks {i j : Nat} (a : 7*(i:Int)=7*(j:Int)) : i=j := by omega

theorem Pump.unique (a : Pump d E l r t v) (b : Pump d E l r u w) : t=u ∧ v=w := by
  induction a generalizing u w with
  | last f =>
    cases b with
    | last g => exact f.unique g
    | next h _ _ _ => exact False.elim (h rfl)
  | next h f g _ ih =>
    cases b with
    | last => exact False.elim (h rfl)
    | next _ m p z =>
      obtain rfl := f.unique m
      obtain rfl := marks (g.exact.trans p.exact.symm)
      obtain ⟨rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl⟩

theorem Expand.unique (a : Expand d j E h t v) (b : Expand d j E h u w) : t=u ∧ v=w := by
  unfold Expand at a b
  split at a <;> rename_i q
  · rw [if_pos q] at b
    exact a.unique b
  rw [if_neg q] at b
  exact a.unique b


theorem finish (a : h<period d k) (b : 4*period d k≤E) :
    ∃ j, j≤k ∧ h<period d j ∧ Finish d E h (7*E) (settled d j h) := by
  obtain ⟨j,t,y,q,z,v⟩ := reset a
  have p : budget d 1≤period d k :=
    ForwardLocal.within d (Nat.two_pow_pos k)
  refine ⟨j,y,q,?_,t,v,by omega⟩
  rw [reaches]
  omega

theorem pump (p : 0<l) (a : l+r<period d k) (b : 4*period d k≤E) :
    ∃ j t, j≤k ∧ l+r<period d j ∧ Pump d E l r t (settled d j (l+r)) ∧
      E+t=8^l*E := by
  induction l generalizing E r with
  | zero => omega
  | succ l ih =>
    by_cases e : l=0
    · subst l
      rw [show 0+1+r=r+1 by omega] at a ⊢
      obtain ⟨j,u,q,z⟩ := finish a b
      exact ⟨j,_,u,q,.last z,by rw [Nat.pow_one];omega⟩
    have g : l+1+r=l+(r+1) := by omega
    rw [g] at a ⊢
    obtain ⟨j,t,u,q,z,y⟩ := ih (r:=r+1) (E:=8*E) (by omega) a (by omega)
    have x : Steps 8 0 (7*E) (7*((8*E:Nat):Int)) := by
      have o := ForwardLocal.steps 8 0 (7*E)
      rwa [show (0:Int)+8*↑(7*E:Nat)=7*((8*E:Nat):Int) by omega] at o
    refine ⟨j,7*E+t,u,q,.next e (by rw [reaches];omega) x z,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    omega

theorem expand (q : i<h) (a : h<period d k) (b : 4*period d k≤E) :
    ∃ j t m, j≤k ∧ h<period d j ∧ i≤m ∧
      Expand d (min 2 i) E h t (settled d j h) ∧ E+t=8^m*E := by
  by_cases y : min 2 i=2
  · obtain ⟨j,t,u,g,v,z⟩ := pump (l:=h) (r:=0) (by omega) a b
    exact ⟨j,t,h,u,g,by omega,by rw [Expand,if_pos y];exact v,z⟩
  obtain ⟨j,u,g,v⟩ := finish a b
  exact ⟨j,_,1,u,g,by omega,by rw [Expand,if_neg y];exact v,by rw [Nat.pow_one];omega⟩

end Rule30.Rotor.Front.Pair.Compass.Winch
