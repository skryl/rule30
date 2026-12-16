import Rule30.PentaTollSwiftHoldStation

/-! A finite-to-infinite principle for sparse eastern inputs.
The locations of the extra highs may depend on the test horizon.
Only their number is bounded. Failure for the current base forces
one of the remaining highs into a finite interval. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1300000

abbrev Test := List Nat → Nat → Prop
def Local (P : Test) :=
  ∀n,∃r,∀u v : List Nat,(∀i,i<r → (i∈u ↔ i∈v)) → (P u n ↔ P v n)
def Down (P : Test) := ∀s j k,j≤k → P s k → P s j
def Possible (P : Test) (base : List Nat) (b n : Nat) :=
  ∃s : List Nat,s.length≤b ∧ P (s++base) n
def Unbounded (P : Test) (base : List Nat) (b : Nat) := ∀n,Possible P base b n

theorem choose {f : Nat → Nat → Prop}
    (down : ∀i j k,j≤k → f i k → f i j) (r : Nat) (h : ∀n,∃i,i<r ∧ f i n) :
    ∃i,i<r ∧ ∀n,f i n := by
  induction r with
  | zero => obtain ⟨_,l,_⟩ := h 0;omega
  | succ r ih =>
    by_cases t : ∀n,f r n
    · exact ⟨r,by omega,t⟩
    obtain ⟨m,v⟩ := Classical.not_forall.mp t
    have s (n : Nat) : ∃i,i<r ∧ f i n := by
      obtain ⟨i,l,g⟩ := h (max m n)
      by_cases e : i=r
      · subst i;exact False.elim (v (down r m _ (by omega) g))
      exact ⟨i,by omega,down i n _ (by omega) g⟩
    obtain ⟨i,u,e⟩ := ih s
    exact ⟨i,by omega,e⟩

variable {P : Test} {base : List Nat} {b : Nat}

theorem Possible.shorten (d : Down P) {j k : Nat} (l : j≤k)
    (h : Possible P base b k) : Possible P base b j := by
  obtain ⟨s,u,t⟩ := h
  exact ⟨s,u,d _ j k l t⟩

theorem next (d : Down P) (q : Local P) (h : Unbounded P base (b+1))
    {k : Nat} (e : ¬P base k) :
    ∃r,∃i,i<r ∧ Unbounded P (i::base) b := by
  obtain ⟨r,lim⟩ := q k
  refine ⟨r,choose (f:=fun i n=>Possible P (i::base) b n)
    (fun _ _ _ l v=>v.shorten d l) r ?_⟩
  intro n
  obtain ⟨s,l,g⟩ := h (max n k)
  have t : ∃i,i∈s ∧ i<r := by
    apply Classical.byContradiction
    intro a
    apply e
    refine (lim (s++base) base ?_).mp (d _ k _ (by omega) g)
    intro i u
    simp [show i∉s from fun z=>a ⟨i,z,u⟩]
  obtain ⟨i,a,u⟩ := t
  obtain ⟨x,y,rfl⟩ := List.append_of_mem a
  refine ⟨i,u,x++y,by simp at l ⊢;omega,?_⟩
  obtain ⟨R,scope⟩ := q n
  refine (scope _ _ ?_).mp (d _ n _ (by omega) g)
  intro j _
  simp only [List.mem_append,List.mem_cons]
  simp only [or_assoc,or_left_comm,or_comm]

theorem uniform (d : Down P) (q : Local P) (base : List Nat) (b : Nat) :
    Unbounded P base b ↔ ∃s : List Nat,s.length≤b ∧ ∀n,P (s++base) n := by
  refine ⟨?_,fun ⟨s,l,h⟩ n=>⟨s,l,h n⟩⟩
  intro h
  induction b generalizing base with
  | zero =>
    refine ⟨[],by decide,?_⟩
    intro n
    obtain ⟨s,l,f⟩ := h n
    obtain rfl := List.length_eq_zero_iff.mp (show s.length=0 by omega)
    exact f
  | succ b ih =>
    by_cases f : ∀n,P base n
    · exact ⟨[],Nat.zero_le _,f⟩
    obtain ⟨k,e⟩ := Classical.not_forall.mp f
    obtain ⟨_,i,_,g⟩ := next d q h e
    obtain ⟨s,l,t⟩ := ih _ g
    refine ⟨s++[i],by simp;omega,fun n=>?_⟩
    rw [List.append_assoc]
    exact t n

theorem fixed (d : Down P) (q : Local P) (b : Nat) :
    (∀n,∃s : List Nat,s.length≤b ∧ P s n) ↔
      ∃s : List Nat,s.length≤b ∧ ∀n,P s n := by
  simpa only [Unbounded,Possible,List.append_nil] using uniform d q [] b

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse
