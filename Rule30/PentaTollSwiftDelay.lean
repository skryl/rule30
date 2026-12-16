import Rule30.PentaTollSwiftIdle

/-! One fixed starting packet and one fixed residue support every
exact waiting time in an arithmetic progression. Each such return
uses just a finite prefix of a genuine later eastern snapshot. -/
namespace Rule30.Penta.Toll.Swift.Idle
set_option Elab.async false
variable {p : Program} {d : Nat} {x y : Row}

theorem chooseResidue (f : Nat → Nat → Prop) (d : Nat)
    (h : ∀k,∃r,r<d ∧ ∀u,u≤k → f r u) : ∃r,r<d ∧ ∀u,f r u := by
  induction d with
  | zero =>
    obtain ⟨_,l,_⟩ := h 0
    omega
  | succ d ih =>
    by_cases a : ∀u,f d u
    · exact ⟨d,Nat.lt_succ_self _,a⟩
    obtain ⟨m,b⟩ := Classical.not_forall.mp a
    obtain ⟨i,l,c⟩ := ih (by
      intro k
      obtain ⟨r,l,g⟩ := h (k+m)
      have t : r≠d := by rintro rfl;exact b (g m (by omega))
      exact ⟨r,by omega,fun _ v => g _ (by omega)⟩)
    exact ⟨i,by omega,c⟩

def Trial (x : Row) (p : Program) (d : Nat) (q : Bool) (t n : Nat) :=
  ∃i,t≤d*i ∧ ∀z : Row,Near (length*n+8) z (scene x (d*i)) →
    Ready z p 0 (q,false) ∧ (∀j,j<n → receive p z j=false) ∧ receive p z n=true

theorem shifted (r : Repeats p d) (e : Fits x p) {i n t : Nat}
    (a : t≤d*i) (s : Near 8 y (scene x (d*i)))
    (b : ∀j,j<n → receive p x (d*i+j)=false) (u : receive p x (d*i+n)=true)
    (k m : Nat) (pos : 0<m) (l : d*k+m=n) :
    Trial x p d (y 5) t m := by
  let j := i+k
  have f : d*j=d*i+d*k := Nat.mul_add _ _ _
  have ready : Ready (scene x (d*j)) p 0 (y 5,false) := by
    have c := e.live (d*j)
    have g : supply p (d*j)=supply p 0 := by simpa only [Nat.zero_add] using r.tape 0 j
    have h : y 5=carry p (receive p x) (d*i) := (s _ (by decide)).trans (e.data _).2
    rw [Ready,g,pair,f,b _ (by omega),unchanged _ _ _ _ (fun _ w => b _ (by omega)),←h] at c
    rw [scene,f]
    exact c
  refine ⟨j,by omega,?_⟩
  intro z v
  have head : Near 8 z (scene x (d*j)) := fun _ z => v _ (by omega)
  refine ⟨head.ready ready,replay r pos ?_ ?_ (Nat.le_refl _) v⟩
  · intro w h
    rw [f,Nat.add_assoc,b _ (by omega)]
  rw [f,Nat.add_assoc,l,u]

def Delays (x : Row) (p : Program) (d : Nat) :=
  ∃q r,r<d ∧ ∀k t,Trial x p d q t (d*(k+1)+r)

theorem delaysFrom (r : Repeats p d) (e : Fits x p)
    (live : ∀t,∃i,t≤i ∧ receive p x i=true)
    (f : ∀n,Dense x p d n y) :
    ∃z,z<d ∧ ∀k t,Trial x p d (y 5) t (d*(k+1)+z) := by
  let good (z a : Nat) := ∀k,k≤a → Trial x p d (y 5) a (d*(k+1)+z)
  have h (a : Nat) : ∃z,z<d ∧ ∀v,v≤a → good z v := by
    obtain ⟨i,n,b,l,s,c,u⟩ := wakes f live 0 (d*(a+1)+a)
    refine ⟨n%d,Nat.mod_lt _ r.1,?_⟩
    intro v w k g
    have small : k+1≤n/d := (Nat.le_div_iff_mul_le r.1).mpr (by
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_left d (show k+1≤a+1 by omega)
      omega)
    have positive : 0<d*(k+1) := Nat.mul_pos r.1 (Nat.zero_lt_succ k)
    apply shifted r e (i:=i) (by omega) s c u (n/d-(k+1)) _ (by omega)
    rw [←Nat.add_assoc,←Nat.mul_add,Nat.sub_add_cancel small,Nat.div_add_mod]
  obtain ⟨z,l,b⟩ := chooseResidue good d h
  refine ⟨z,l,?_⟩
  intro k t
  obtain ⟨i,u,v⟩ := b (k+t) k (by omega)
  exact ⟨i,by omega,v⟩

theorem delays (r : Repeats p d) (e : Fits x p)
    (live : ∀t,∃i,t≤i ∧ receive p x i=true)
    (gaps : ∀t n,∃j,t≤j ∧ ∀i,i<n → receive p x (j+i)=false) : Delays x p d := by
  obtain ⟨y,f⟩ := limit (base r e gaps)
  exact ⟨y 5,delaysFrom r e live f⟩

end Rule30.Penta.Toll.Swift.Idle
