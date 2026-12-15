import Rule30.DoubleLiveRouteMixPower

/-!
An exact finite horizon for every mixed program, including arbitrary
failed-test continuations, cycles and the zero input. Only the number
of control labels and the bit length of the operand contribute.
-/
namespace Rule30.Two.Mix
open Quotient

def horizon (count m : Nat) := (m.log2+1)*count

variable {count n m : Nat} {p : Program (Fin count)} {q : Fin count}

theorem height (b : n≤m) : n.log2≤m.log2 := by
  by_cases h : n=0
  · simp [h]
  exact (Nat.le_log2 (show m≠0 by omega)).mpr (Nat.le_trans (Nat.log2_self_le h) b)

theorem Mixed.repeat (a : Mixed p) (b : n≤m) (q : Fin count) :
    ∃ i j, i<j ∧ j≤horizon count m ∧ state p q n i=state p q n j := by
  obtain ⟨c,u,v,f,e,h⟩ := split n
  have l := Nat.le_trans h (height b)
  let r := fun t => Classical.choose (a.invariant f e q t)
  have y (t) : r t≤m.log2 ∧ (state p q n t).2=value c (r t) (u+v-r t) := by
    obtain ⟨s,j,d⟩ := Classical.choose_spec (a.invariant f e q t)
    change r t+s=u+v at j
    exact ⟨by omega,by rw [show u+v-r t=s by omega];exact d⟩
  let w := m.log2+1
  let g := fun t => w*(state p q n t).1.val+r t
  have bound (t) : g t<horizon count m := by
    let z := (state p q n t).1
    have d := Nat.mul_le_mul_left w (show z.val+1≤count from z.isLt)
    rw [Nat.mul_succ] at d
    have h := (y t).1
    change w*z.val+r t<w*count
    unfold w at *;omega
  have rem (t) : g t%w=r t :=
    (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (y t).1))
  have div (t) : g t/w=(state p q n t).1.val := by
    rw [show g t=w*(state p q n t).1.val+r t by rfl,Nat.mul_add_div (Nat.succ_pos _),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le (y t).1),Nat.add_zero]
  obtain ⟨i,j,ij,jm,eq⟩ := Cascade.duplicate (horizon count m) g bound
  refine ⟨i,j,ij,jm,Prod.ext ?_ ?_⟩
  · apply Fin.ext
    rw [← div i,← div j,eq]
  rw [(y i).2,(y j).2,← rem i,← rem j,eq]

theorem Mixed.cover (a : Mixed p) (b : n≤m) (q : Fin count) (t : Nat) :
    ∃ r, r<horizon count m ∧ state p q n t=state p q n r := by
  obtain ⟨i,j,u,v,h⟩ := a.repeat b q
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases g : t<horizon count m
    · exact ⟨t,g,rfl⟩
    obtain ⟨r,d,e⟩ := ih (i+(t-j)) (by omega)
    refine ⟨r,d,?_⟩
    rw [← e]
    calc
      _ = state p q n (j+(t-j)) := by rw [show j+(t-j)=t by omega]
      _ = _ := by unfold state;rw [compose,compose,show iterateSource (next p) (q,n) j=
        iterateSource (next p) (q,n) i from h.symm]

theorem Mixed.deadline (a : Mixed p) (b : n≤m) (q : Fin count) :
    Halts (step (code p)) (stopped (code p)) (start (q,n)) ↔
      ∃ k, k<horizon count m ∧ done p (state p q n k) := by
  rw [← equivalent]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨r,l,e⟩ := a.cover b q t
    exact ⟨r,l,by rw [← e];exact h⟩
  exact fun ⟨r,_,h⟩ => ⟨r,h⟩

theorem Mixed.final (a : Mixed p) (b : n≤m) (q : Fin count) :
    Halts (step (code p)) (stopped (code p)) (start (q,n)) ↔
      done p (state p q n (horizon count m)) := by
  constructor
  · intro h
    obtain ⟨k,l,g⟩ := (a.deadline b q).mp h
    have fixed : ∀ t, state p q n (k+t)=state p q n k := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [← Nat.add_assoc,state_next,ih]
        unfold done at g
        simp [next,g]
    rw [← show k+(horizon count m-k)=horizon count m by omega,fixed]
    exact g
  intro h
  exact (equivalent _ _).mp ⟨_,h⟩

end Rule30.Two.Mix
