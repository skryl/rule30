import Rule30.ForwardLoomHistoryTest

/-! A finite search. No input, observation time, strobe multiplier
or candidate tape is given to recover. -/
namespace Rule30.SparseTag.History
open Visit (passes)

def trial (r : Int) (m n : Nat) (b : Bool) : Visit :=
  ⟨m,n,b,(r-Visit.edge ⟨m,n,b,0⟩).toNat⟩

def candidates (r : Int) (q : Nat) : List Visit :=
  (List.range q).flatMap fun m =>
    (List.range q).flatMap fun n => [false,true].map (trial r m n)

def recover (r : Int) (x : Bits) := (candidates r x.length).find? (passes r x)

variable {v : Visit} {r : Int} {q : Nat} {x : Bits}

theorem proposal (v : Visit) : trial v.edge v.m v.n v.b=v := by
  obtain ⟨m,n,b,t⟩ := v
  dsimp only [trial,Visit.edge]
  rw [show ((ForwardLoom.Duel.Layout.ridge program+(↑t-(plan m n).offset))-
    (ForwardLoom.Duel.Layout.ridge program+(↑(0:Nat)-(plan m n).offset))).toNat=t by omega]

theorem present (h : span v.size<q) : v∈candidates v.edge q := by
  have a := upperBound v.size
  have b : v.m<q ∧ v.n<q := by
    dsimp [Visit.size,Duel.size] at a h
    omega
  refine List.mem_flatMap.mpr ⟨v.m,List.mem_range.mpr b.1,List.mem_flatMap.mpr
    ⟨v.n,List.mem_range.mpr b.2,List.mem_map.mpr ⟨v.b,?_,proposal _⟩⟩⟩
  cases v.b <;> simp

theorem recovered : recover r x=some v ↔ passes r x v=true := by
  refine ⟨fun h => List.find?_some h,?_⟩
  intro a
  obtain ⟨e,l,_⟩ := Visit.accepts.mp a
  subst r
  unfold recover
  cases g : (candidates v.edge x.length).find? (passes v.edge x) with
  | none => exact False.elim ((List.find?_eq_none.mp g) _ (present l) a)
  | some w => rw [Visit.comparable (List.find?_some g) a]

theorem history (v w : Visit) (q : Nat) :
    recover v.edge (sample v.row v.edge q)=some w ↔ w=v ∧ span v.size<q := by
  rw [recovered,Visit.check]

theorem enoughCells (v : Visit) (h : span v.size<q) :
    recover v.edge (sample v.row v.edge q)=some v :=
  (history v _ q).mpr ⟨rfl,h⟩

theorem insufficient (v : Visit) (h : q≤span v.size) :
    recover v.edge (sample v.row v.edge q)=none := by
  cases e : recover v.edge (sample v.row v.edge q) with
  | none => rfl
  | some w => exact False.elim ((Nat.not_lt_of_ge h) ((history v w q).mp e).2)

end Rule30.SparseTag.History
