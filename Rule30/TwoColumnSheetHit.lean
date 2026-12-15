import Rule30.TwoColumnSheetCode

/-! Each hit on a partially specialized input identifies exactly
one accepting path. This holds at any truncation depth. -/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}
open Paths (Path Atom Place beginAt)
variable {q : Label m} {free : Mask m} {w : Path m}

theorem interval (u : Deck) (v : t<clock u d) :
    ∃ h, h<d ∧ clock u h≤t ∧ t<clock u (h+1) := by
  induction d with
  | zero => simp [clock,stack] at v
  | succ d ih =>
    by_cases l : clock u d≤t
    · exact ⟨d,by omega,l,v⟩
    obtain ⟨h,e,r,k⟩ := ih (by omega)
    exact ⟨h,by omega,r,k⟩

theorem decode (g : detector.fires (run (row (deck p free s b) d) t)) :
    ∃ h, ∃ i, ∃ e : i<(jobs p free s.pc b h).length,
      t=13*((stack (deck p free s b) h).length+i)+1 ∧
      First.verdict p s (jobs p free s.pc b h)[i]=true := by
  let u := deck p free s b
  obtain ⟨h,r,l,v⟩ := interval u (Nat.lt_of_not_ge (fun e => silent u e g))
  rw [encode] at g
  obtain ⟨k,rfl,z⟩ := (allTicks _ _).mp g
  unfold clock at l v
  rw [length] at v
  let i := k-(stack u h).length
  have e : k=(stack u h).length+i := by unfold i;omega
  rw [e,opening u r (by omega)] at z
  by_cases f : i<(u h).length
  · simp only [u,deck,List.length_map] at f
    rw [show u h=(jobs p free s.pc b h).map (trial p s) from rfl,
      List.getElem?_map,List.getElem?_eq_getElem f] at z
    have w := (List.mem_filter.mp (List.getElem_mem f)).1
    exact ⟨h,i,f,by rw [e],(accepted p w).mp z⟩
  rw [List.getElem?_eq_none (by omega)] at z
  contradiction

theorem single (a : detector.fires (run (row (deck p free s b) d) i))
    (c : detector.fires (run (row (deck p free s b) d) j)) : i=j := by
  obtain ⟨h,r,l,x,u⟩ := decode a
  obtain ⟨k,v,w,y,z⟩ := decode c
  have e := First.unique p s _ _ u z
  have t := congrArg List.length e
  rw [(member (List.mem_filter.mp (List.getElem_mem l)).1).1,
    (member (List.mem_filter.mp (List.getElem_mem w)).1).1] at t
  subst k
  have g : (jobs p free s.pc b h).Nodup := List.Pairwise.filter _ (distinct _ _ _)
  have a0 := List.pairwise_iff_getElem.mp g
  rcases Nat.lt_trichotomy r v with t|t|t
  · exact False.elim (a0 _ _ l w t e)
  · omega
  exact False.elim (a0 _ _ w l t e.symm)

theorem stack_eq {u v : Deck} (l : ∀ i, i<d → u i=v i) : stack u d=stack v d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [stack,stack,ih (fun i e => l _ (by omega)),l d (by omega)]

theorem replace {u v : Deck} (l : ∀ i, i<d → u i=v i) : row u d=row v d := by
  have g := stack_eq l
  unfold row data readout clock
  rw [g]

end Rule30.Two.Column.Path.Sheet
