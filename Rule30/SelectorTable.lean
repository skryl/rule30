import Rule30.SelectorSum

/-!
There is one product per address. The first factor tests its
data bit. The other factors compare the supplied address with
that product's fixed address. No table bit or address enters
the compiler. The same layout works for all valuations.
-/
namespace Rule30.Selector

abbrev Address (k : Nat) := Fin k → Bool
abbrev Table (k : Nat) := Address k → Bool

variable {k : Nat}

def prependBit (b : Bool) (a : Address k) : Address (k+1) :=
  Fin.cases (motive:=fun _ => Bool) b a

def addresses : (k : Nat) → List (Address k)
  | 0 => [fun _ => false]
  | k+1 => (addresses k).map (prependBit false) ++ (addresses k).map (prependBit true)

theorem size (k : Nat) : (addresses k).length=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [addresses,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem present (a : Address k) : a ∈ addresses k := by
  induction k with
  | zero =>
    have e : a=fun _ => false := by funext j;exact Fin.elim0 j
    simp [addresses,e]
  | succ k ih =>
    let b : Address k := fun i => a i.succ
    have e : prependBit (a 0) b=a := by
      funext i
      cases i using Fin.cases <;> simp [prependBit,b]
    rw [addresses,List.mem_append]
    cases h : a 0
    · exact Or.inl (List.mem_map.mpr ⟨b,ih b,by rwa [h] at e⟩)
    exact Or.inr (List.mem_map.mpr ⟨b,ih b,by rwa [h] at e⟩)

theorem unique (k : Nat) : (addresses k).Nodup := by
  induction k with
  | zero => simp [addresses]
  | succ k ih =>
    have v (b : Bool) : ((addresses k).map (prependBit b)).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ ih
      intro u w ne h
      exact ne (by funext i;simpa [prependBit] using congrFun h i.succ)
    rw [addresses,List.Nodup,List.pairwise_append]
    refine ⟨v false,v true,?_⟩
    intro a ha b hb h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    have := congrFun h 0
    simp [prependBit] at this

inductive Input (k : Nat) where
  | data (a : Address k)
  | index (j : Fin k)

def given (f : Table k) (z : Address k) : Input k → Bool
  | .data a => f a
  | .index j => z j

def clause (a : Address k) : Product (Input k) :=
  (.data a,true)::List.ofFn fun j => (.index j,a j)

def program (k : Nat) : Terms (Input k) := (addresses k).map clause

theorem arity (a : Address k) : (clause a).length=k+1 := by simp [clause]

theorem selected (f : Table k) (z a : Address k) :
    agrees (given f z) (clause a)=true ↔ f a=true ∧ z=a := by
  rw [agrees,clause,List.all_cons,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨q,h⟩
    refine ⟨by simpa [given] using q,?_⟩
    funext j
    exact beq_iff_eq.mp (h _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  rintro ⟨q,rfl⟩
  refine ⟨by simp [given,q],?_⟩
  intro p hp
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  simp [given]

theorem truth (f : Table k) (z : Address k) :
    saved (given f z) (program k)=(f z).toNat := by
  classical
  have aux (l : List (Address k)) (u : l.Nodup) :
      saved (given f z) (l.map clause)=
        (if f z=true ∧ z∈l then 1 else 0) := by
    classical
    induction l with
    | nil => simp [saved]
    | cons a l ih =>
      obtain ⟨e,h⟩ := List.nodup_cons.mp u
      rw [List.map_cons,saved,ih h]
      cases t : agrees (given f z) (clause a)
      · have b : ¬(f a=true ∧ z=a) := by rw [←selected f z a,t];decide
        by_cases hz : z=a
        · subst a
          simp_all
        simp [hz]
      · obtain ⟨v,rfl⟩ := (selected f z a).mp t
        simp [v,e]
  unfold program
  rw [aux _ (unique k)]
  cases t : f z <;> simp [t,present]

def wires (k : Nat) := lengthOf (k+1)*2^k
def charge (k : Nat) := pulses (k+1)*2^k

theorem shape (k : Nat) : span (program k)=wires k ∧ budget (program k)=charge k := by
  have e (a : Product (Input k)) (h : a∈program k) : a.length=k+1 := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact arity z
  have g := rectangle (program k) (k+1) e
  simpa only [program,wires,charge,List.length_map,size] using g

end Rule30.Selector
