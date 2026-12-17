import Rule30.BobbinLogicEnergyNormal
import Rule30.BobbinLogicBranchSharp

/-! A productive word acts with infinite order on the tree of cursor
histories. In fact every power of five occurs as an exact orbit size,
with an explicit bound on the depth needed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below rep)
open Branch (sec jump)
set_option Elab.async false

theorem dead {w : Tape} (h : mass w=0) (i : Digit) : sec w i=[] :=
  List.eq_nil_of_length_eq_zero ((mass.length w i).trans h)

def Active (w : Tape) := 0<mass w ∧ jump w≠0

theorem firstActive (w s : Tape) (a : Active (below w s)) :
    ∃t : Tape,t.length≤s.length ∧ act w t=t ∧ Active (below w t) := by
  induction s generalizing w with
  | nil => exact ⟨[],Nat.le_refl _,rfl,a⟩
  | cons i s ih =>
    have h : 0<mass w := by
      apply Nat.pos_of_ne_zero
      intro z
      change Active (below (sec w i) s) at a
      rw [dead z,(Drift.Sends.empty _).2] at a
      exact Nat.lt_irrefl _ a.1
    by_cases p : jump w=0
    · obtain ⟨t,l,e,g⟩ := ih (sec w i) a
      refine ⟨i::t,by simp;omega,?_,g⟩
      unfold jump at p
      rw [act,Affine.endAt,p,(show ∀x : Digit,x+0=x by decide)]
      exact congrArg (List.cons _) e
    exact ⟨[],Nat.zero_le _,rfl,h,p⟩

theorem split (w : Tape) (k : Nat) (h : 0<mass w) (b : mass w<5^k) :
    ∃t : Tape,t.length≤(36*k+35)*mass w+1 ∧ act w t=t ∧ Active (below w t) := by
  obtain ⟨s,l,d⟩ := normalize w k h b
  have a : Active (below w (s++[0])) := by
    rw [Action.below.append,d]
    exact ⟨by decide,by decide⟩
  obtain ⟨t,j,u⟩ := firstActive w _ a
  exact ⟨t,by simp at j;omega,u⟩

theorem period (w : Tape) (e k : Nat) (h : 0<mass w) (b : 5^e*mass w<5^k) :
    ∃s : Tape,s.length≤(36*k+35)*(5^e*mass w)+2 ∧
      ∀n,act (rep w n) s=s ↔ 5^(e+1)∣n := by
  obtain ⟨s,l,u,a⟩ := split (rep w (5^e)) k (by
    rw [mass.repEq];exact Nat.mul_pos (Nat.pow_pos (by decide)) h) (by rw [mass.repEq];exact b)
  rw [mass.repEq] at l
  have j : Action.shift (rep w (5^e)) s≠0 := by
    rw [Action.shift,Affine.endAt,(show ∀x : Digit,0+x=x by decide)]
    exact a.2
  have p : act (rep w (5^e)) (s++[0])≠s++[0] := by
    rw [Action.last,u,(show ∀x : Digit,0+x=x by decide)]
    intro m
    exact j (List.cons.inj (List.append_cancel_left m)).1
  have q : act (rep w (5^(e+1))) (s++[0])=s++[0] := by
    have d (i : Digit) : act (rep w (5^e)) (s++[i])=s++[i+Action.shift (rep w (5^e)) s] := by
      rw [Action.last,u]
    rw [Nat.pow_succ,Action.rep.mul]
    simp only [rep,Action.append,Action.none,d]
    rw [(show ∀x : Digit,0+x+x+x+x+x=0 by decide)]
  exact ⟨s++[0],by simp;omega,fun n => ⟨Branch.divisible _ n q p,
     by rintro ⟨d,rfl⟩;exact Branch.powerReturn q d⟩⟩

theorem bound (n : Nat) : n<5^n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) n)

theorem finiteOrder (w : Tape) :
    (∃n : Nat,0<n ∧ ∀s,act (rep w n) s=s) ↔ mass w=0 := by
  constructor
  · rintro ⟨n,p,e⟩
    apply Classical.byContradiction
    intro h
    obtain ⟨s,_,g⟩ := period w n _ (Nat.pos_of_ne_zero h) (bound _)
    have l := Nat.le_of_dvd p ((g n).mp (e s))
    have a := bound (n+1)
    omega
  intro z
  refine ⟨5,by decide,?_⟩
  intro s
  cases s with
  | nil => rfl
  | cons i s =>
    rw [Action.rep.first]
    have l : mass (rep w 5)=0 := by rw [mass.repEq,z,Nat.mul_zero]
    change i::act (sec (rep w 5) i) s=_
    rw [dead l,Action.none]

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
