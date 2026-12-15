import Rule30.QuickStopFreeFreshCount
import Rule30.QuickStopFreeFreshPath

/-! No long block of missed trials can keep site 26 constant at
trial boundaries. The bound applies to finite waits and to permanent
silence with no restriction on the initial eastern tail. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

def sample26 (x : Row) (k : Nat) := run x (11*k) 26

variable {x : Row} {k : Nat}

theorem change (a : Primed x) (l : 3≤k) (b : Bool)
    (p : ∀ i≤k+depth b,issued x i=false) :
    ∃ j,k≤j ∧ j≤k+depth b ∧ sample26 x j≠b := by
  apply Classical.byContradiction
  intro h
  have u (j : Nat) (e : j≤depth b) : sample26 x (k+j)=b := by
    exact Classical.byContradiction (fun v => h ⟨_,by omega,by omega,v⟩)
  have y := from_row a l p u
  rw [exhausted,Nat.zero_testBit] at y
  contradiction

theorem both (a : Primed x) (l : 3≤k) (p : ∀ i≤k+13,issued x i=false) :
    (∃ j,k≤j ∧ j≤k+10 ∧ sample26 x j=false) ∧
    (∃ j,k≤j ∧ j≤k+13 ∧ sample26 x j=true) := by
  obtain ⟨i,m,q,d⟩ := change a l true (fun j e => p j (by change j≤k+10 at e;omega))
  obtain ⟨j,r,s,e⟩ := change a l false p
  exact ⟨⟨_,m,q,Bool.eq_false_iff.mpr d⟩,⟨_,r,s,by cases h : sample26 x j <;> simp_all⟩⟩

theorem edge (a : Primed x) (l : 3≤k) (p : ∀ i≤k+13,issued x i=false) :
    ∃ j,k≤j ∧ j<k+13 ∧ run x (11*j) 26≠run x (11*j+11) 26 := by
  apply Classical.byContradiction
  intro h
  have f (j : Nat) (m : k≤j) (w : j≤k+13) : sample26 x j=sample26 x k := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases s : k=j+1
      · rw [s]
      rw [←ih (by omega) (by omega),sample26,Nat.mul_succ]
      exact Eq.symm (Classical.byContradiction (fun z => h ⟨j,by omega,by omega,z⟩))
  obtain ⟨⟨i,e,u,v⟩,⟨j,c,d,y⟩⟩ := both a l p
  rw [f i e (by omega)] at v
  rw [f j c d] at y
  exact Bool.false_ne_true (v.symm.trans y)

theorem waiting (a : Primed x) (p : ∀ j,issued x j=false) (t : Nat) :
    (∀ r,run x r 3=idle r) ∧
    ∃ u,t≤u ∧ u≤t+165 ∧ u%11=0 ∧ run x u 26≠run x (u+11) 26 := by
  obtain ⟨j,l,m,w⟩ := edge a (k:=max 3 ((t+10)/11)) (by omega) (fun i _ => p i)
  refine ⟨?_,11*j,by omega,by omega,by omega,w⟩
  intro r
  exact a.running (k:=r+1) (fun i _ => p i) (by omega)

end Rule30.Quick.Stop.Free.Port.Fresh
