import Rule30.TwoColumnSheet

/-! Timed simulation from any finite list of stage tests. The
simulation may continue indefinitely after the last active job. -/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}

def matchesAt (p : Table m) (s : State m) (u : Deck) (d : Nat) :=
  ∀ h, (h<d ∧ ∃ a∈u h, a.accept=true) ↔ First.atStep p s h

variable {u : Deck}

theorem stage (v : matchesAt p s u d) (h : Nat) :
    (∃ t, clock u h≤t ∧ t<clock u (h+1) ∧ detector.fires (run (row u d) t)) ↔
    First.atStep p s h := (detect _ _ _).trans (v h)

def Rel (p : Table m) (c : State m) (x : Row) :=
  ∃ (s : State m) (u : Deck) (d h : Nat), matchesAt p s u d ∧ c=stateAt p s h ∧
  x=run (row u d) (clock u h) ∧ ∀ j, j<h → ¬stopped p (stateAt p s j)

def simulation (p : Table m) : Realizes p detector where
  Rel := Rel p
  finish := by
    rintro _ _ ⟨s,u,d,h,g,rfl,rfl,v⟩ e
    obtain ⟨t,a,_,w⟩ := (stage g h).mpr ⟨e,v⟩
    exact ⟨t-clock u h,by rw [←run_add,Nat.add_sub_of_le a];exact w⟩
  advance := by
    rintro _ _ ⟨s,u,d,h,g,rfl,rfl,v⟩ e
    have w := later u h
    refine ⟨clock u (h+1)-clock u h,by omega,?_,?_⟩
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt w)]
      refine ⟨s,u,d,h+1,g,(Height.last _ _ _).symm,rfl,?_⟩
      intro j a
      by_cases f : j=h
      · rwa [f]
      exact v j (by omega)
    intro t a b
    rw [←run_add] at b
    exact e ((stage g h).mp ⟨_,by omega,by omega,b⟩).1

theorem launch (v : matchesAt p s u d) : (simulation p).Rel s (row u d) :=
  ⟨s,u,d,0,v,rfl,rfl,fun i l => by omega⟩

theorem correct (v : matchesAt p s u d) :
    Halts (step p) (stopped p) s ↔ detector.eventually (row u d) :=
  (simulation p).correct (launch v)

theorem trim {k : Nat} (v : matchesAt p s u d) (l : k≤d) (t : ∀ h, k≤h → h<d → u h=[]) :
    matchesAt p s u k := by
  intro h
  rw [← v h]
  constructor
  · exact fun a => ⟨by have := a.1;omega,a.2⟩
  rintro ⟨a,b⟩
  refine ⟨?_,b⟩
  apply Nat.lt_of_not_ge
  intro g
  rw [t h g a] at b
  simp at b

theorem patch (u : Deck) (d : Nat) :
    (Stream.encode.data (data u d)).length=52*(stack u d).length+1 := by
  simp only [data,bits,clock,Stream.encode,List.length_map,List.length_ofFn,List.length_range]
  omega

end Rule30.Two.Column.Path.Sheet
