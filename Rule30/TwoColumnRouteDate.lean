import Rule30.TwoColumnRouteArea

/-! The single unqualified detector date recovers both initial operands
even when two different pairs have exactly the same first halt depth. -/
namespace Rule30.Two.Column.Path.Route
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {q r z : Label m} {b : Nat} {s : State m} {t : Nat}

theorem from_date (c : covers s b) (a : hit p s b t) :
    ∃ h, First.atStep p s h ∧ atSlot s.pc b (t/13)=some (Paths.history p s h) := by
  obtain ⟨h,l,u⟩ := locate_hit _ _ _ a
  obtain ⟨j,e,d,v⟩ := decode _ _ _ l u a
  have f := (First.verdict_iff _ _ _).mp v
  rw [(member (List.getElem_mem e)).1] at f
  exact ⟨h,(stage p s b c).mp ⟨_,l,u,a⟩,by
    rw [show t/13=count s.pc b h+j by omega,active _ _ _ _ e,f.1]⟩

def decodePair (r : Label m) (b t : Nat) := (atSlot r b (t/13)).map counts

theorem inverse (g : p r=.decX r q) (l : p q=.decY r z) (e : p z=.halt)
    {x y : Nat} (u : x<b) (v : y<b) (a : hit p ⟨r,x,y⟩ b t) :
    decodePair r b t=some (x,y) := by
  obtain ⟨h,f,k⟩ := from_date ⟨u,v⟩ a
  have a0 := long g l e x y
  have eq : h=x+2*y+2 := by
    rcases Nat.lt_trichotomy h (x+2*y+2) with i|i|i
    · exact False.elim (a0.2 h i f.1)
    · exact i
    exact False.elim (f.2 _ i a0.1)
  subst h
  change atSlot r b (t/13)=_ at k
  rw [decodePair,k,Option.map,recover g l]

theorem transmitted (g : p r=.decX r q) (l : p q=.decY r z) (e : p z=.halt)
    {x y : Nat} (u : x<b) (v : y<b) :
    ∃ t, hit p ⟨r,x,y⟩ b t ∧ decodePair r b t=some (x,y) ∧
      ∀ j, hit p ⟨r,x,y⟩ b j → j=t := by
  obtain ⟨i,_,_,w⟩ := (stage p ⟨r,x,y⟩ b ⟨u,v⟩).mpr (long g l e x y)
  exact ⟨i,w,inverse g l e u v w,fun j a => unique _ _ _ a w⟩

theorem min_space (p : Table 2) (r q z : Label 2) (g : p r=.decX r q)
    (l : p q=.decY r z) (e : p z=.halt) (s : State 2) (i : s.pc=r) :
    52*(3*capacity s+capacity s*capacity s)+1≤
      (Stream.encode.data (Triple.program p s)).length := by
  have h := area g l e (Nat.lt_of_le_of_lt (Nat.zero_le _) (fits s).1)
  rw [Triple.program,space,i]
  omega

end Rule30.Two.Column.Path.Route
