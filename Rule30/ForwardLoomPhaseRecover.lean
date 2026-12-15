import Rule30.ForwardLoomPhaseTest

/-! A finite search. No input, observation time, strobe multiplier
or candidate tape is given to recover. -/
namespace Rule30.SparseTag.Tuned
open Visit (passes)
open History (span upperBound)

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

theorem present (h : span v.size≤q) : v∈candidates v.edge q := by
  have a := upperBound v.size
  have b : v.m<q ∧ v.n<q := by
    dsimp [Visit.size,Duel.size] at a h
    omega
  refine List.mem_flatMap.mpr ⟨v.m,List.mem_range.mpr b.1,List.mem_flatMap.mpr
    ⟨v.n,List.mem_range.mpr b.2,List.mem_map.mpr ⟨v.b,?_,proposal _⟩⟩⟩
  cases v.b <;> simp

theorem Visit.Track.result {y : Row} (a : v.Track y) (w : Visit) (q : Nat) :
    recover v.edge (History.sample y v.edge q)=some w ↔ w=v ∧ span v.size≤q := by
  constructor
  · intro h
    exact (a.matching _ _).mp (List.find?_some h)
  rintro ⟨rfl,l⟩
  rw [recover,show (History.sample y w.edge q).length=q by
    rw [History.sample,List.length_ofFn]]
  cases g : (candidates w.edge q).find? (passes w.edge (History.sample y w.edge q)) with
  | none =>
    exact False.elim (List.find?_eq_none.mp g _ (present l)
      ((a.matching w q).mpr ⟨rfl,l⟩))
  | some z => rw [a.shrunk (List.find?_some g)]

theorem Visit.Track.history {y : Row} (a : v.Track y) (l : span v.size≤q) :
    recover v.edge (History.sample y v.edge q)=some v :=
  (a.result _ q).mpr ⟨rfl,l⟩

theorem history (v : Visit) (l : span v.size≤q) :
    recover v.edge (History.sample v.row v.edge q)=some v := v.tracked.history l

theorem unique {v w : Visit} (h : v.row=w.row) : v=w :=
  v.tracked.unique (by rw [h];exact w.tracked)

end Rule30.SparseTag.Tuned
