import Rule30.BobbinLogicRadixLanguage
import Rule30.BobbinLogicBranchSharp

/-! Through any fixed number of actual sweeps, the observed low
digits determine everything except a fresh repeated block. Its
multiplicity is exactly the unread quotient. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (rep)
open Branch (Quiet rank)
set_option Elab.async false

def Seen (x : Register) (s : Tape) (t : Nat) (y : Register) :=
  ∃u v z,Trace x s u z ∧ Before z v ∧ u+v=t ∧ orbit z v=y

variable {x y : Register} {s : Tape} {t k : Nat}

theorem Seen.actual (h : Seen x s t y) (n : Nat) :
    turns (input x (value s n)) t=input y n := by
  obtain ⟨u,v,z,a,b,rfl,rfl⟩ := h
  rw [turns.add,a.real,b.actual]

theorem Seen.capacity (h : Seen x s t y) : s.length≤rank t := by
  obtain ⟨u,v,z,a,b,rfl,rfl⟩ := h
  have p := a.capacity
  unfold rank;omega

theorem Seen.more {d : Digit} (f : Fires x k)
    (h : Seen (branch (orbit x k) d) s t y) : Seen x (d::s) (k+1+t) y := by
  obtain ⟨u,v,z,a,b,rfl,rfl⟩ := h
  exact ⟨k+1+u,v,z,Trace.more d f a,b,by omega,rfl⟩

theorem observed (x : Register) (t n : Nat) :
    ∃s m y,value s m=n ∧ Seen x s t y := by
  induction t using Nat.strongRecOn generalizing x n with
  | ind t ih =>
    by_cases a : ∃i,i<t ∧ ¬Quiet (orbit x i).block
    · obtain ⟨i,l,z⟩ := a
      obtain ⟨k,e,f⟩ := first x i z
      obtain ⟨s,m,y,u,r⟩ := ih (t-(k+1)) (by omega)
        (branch (orbit x k) (phase n)) (n/5)
      refine ⟨phase n::s,m,y,?_,?_⟩
      · rw [value,u]
        exact (Nat.add_comm ..).trans (Nat.mod_add_div n 5)
      have b := r.more f
      rwa [Nat.add_sub_of_le (show k+1≤t by omega)] at b
    have h : Before x t := fun i l => Classical.byContradiction (fun z => a ⟨i,l,z⟩)
    exact ⟨[],n,orbit x t,rfl,0,t,x,Trace.done _,h,Nat.zero_add _,rfl⟩

def regroup (x : Register) (m d : Nat) : Register :=
  ⟨x.write,x.left,rep x.block m,rep x.block d++x.right⟩

theorem regroup.exact (x : Register) (m d n : Nat) :
    input x (d+m*n)=input (regroup x m d) n := by
  rw [Nat.add_comm,input,Action.rep.add,Action.rep.mul]
  simp only [input,regroup,List.append_assoc]

/-- The offset d need not be less than the modulus. Quantification
over all n means that this is one common output register. -/
theorem affine (x : Register) (t d : Nat) :
    ∃y : Register,∀n,turns (input x (d+5^rank t*n)) t=input y n := by
  obtain ⟨s,m,y,e,h⟩ := observed x t d
  obtain ⟨a,l⟩ := Nat.exists_eq_add_of_le h.capacity
  refine ⟨regroup y (5^a) m,?_⟩
  intro n
  rw [l,Nat.pow_add,Nat.mul_assoc,←e,←value.shift,h.actual,regroup.exact]

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
