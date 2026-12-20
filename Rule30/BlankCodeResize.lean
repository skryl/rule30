import Rule30.BlankCodeSeventh

/-!
Resizing a copy is harmless while it includes all its high
sites and still fits before the following start.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

def Apart (n : Nat) (S : Int → Prop) := ∀i j, S i → S j → i<j → i+↑n≤j

theorem Apart.weaken (p : Apart n S) (l : m≤n) : Apart m S := by
  intro i j a c h
  have := p i j a c h
  omega

theorem Copies.trailing (q : Copies m x b S) (v : Last m (fromEdge x b) d)
    (sep : Apart n S) (a : S i) (l : d<r) (h : r<↑n) :
    x (b+i+r)=false := by
  rw [Int.add_assoc]
  cases e : x (b+(i+r))
  · rfl
  obtain ⟨j,s,u,g⟩ := q.locate v e
  have := sep _ _ a s (by omega)
  omega

theorem Copies.resize (q : Copies m x b S) (v : Last m (fromEdge x b) d)
    (sep : Apart n S) (room : d<↑n) :
    Copies n x b S ∧ Last n (fromEdge x b) d := by
  have zero (r : Int) (l : d<r) (h : r<↑n) : x (b+r)=false := by
    simpa only [Int.add_zero] using q.trailing v sep q.first l h
  refine ⟨⟨q.first,sep,?_,?_⟩,⟨v.lo,room,v.on,zero⟩⟩
  · intro i s j l h
    by_cases p : d<j
    · rw [q.trailing v sep s p h,zero _ p h,Bool.and_false]
    exact q.matchAt i s j l (by have := v.hi;omega)
  intro r e
  obtain ⟨i,s,l,a⟩ := q.locate v e
  exact ⟨i,s,l,by omega⟩

/-- Test for repeated copies with a required amount of blank
space after each copy. The word itself may have width one. -/
def Separated (x : Row) (b : Int) (gap : Nat) :=
  ∃ S : Int → Prop, (∃i, 0<i ∧ S i) ∧
    ∃m : Nat, 0<m ∧ Copies m x b S ∧ Apart (m+gap) S

def Repeated (x : Row) (b : Int) :=
  ∃ S : Int → Prop, (∃i, 0<i ∧ S i) ∧ ∃m : Nat, 2≤m ∧ Copies m x b S

theorem Separated.weaken {gap gap' : Nat} (p : Separated x b gap)
    (l : gap'≤gap) : Separated x b gap' := by
  obtain ⟨S,c,m,g,q,z⟩ := p
  exact ⟨S,c,m,g,q,z.weaken (by omega)⟩

end Rule30.BlankCode
