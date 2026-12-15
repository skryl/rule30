import Rule30.TagRelayPermitAlarm

/-! A diagnostic sets the permit at any turn. No later row is edited.
The alternative orbit has its own exact alarm times, including all
windows that straddle the changed cell. -/
namespace Rule30.TagRelay.Permit
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home

def edited (x : Row) (k : Nat) (v : Bool) (t : Nat) :=
  if t<date k then run x t else run (change x k v) (t-date k)

def out (p : Script) (i : Value) (k : Nat) (v : Bool) :=
  write (p k) (state (maps p) 0 i k) v
def altered (p : Script) (i : Value) (k : Nat) (v : Bool) (j : Nat) :=
  if j≤k then state (maps p) 0 i j else
  state (maps p) (k+1) (out p i k v) (j-(k+1))

variable {x : Row} {p : Script} {i : Value} {k j t : Nat} {v : Bool}

theorem after (x : Row) (k : Nat) (v : Bool) (t : Nat) :
    edited x k v (date k+t)=run (change x k v) t := by
  rw [edited,if_neg (by omega),Nat.add_sub_cancel_left]

theorem later (x : Row) (k : Nat) (v : Bool) (t : Nat) :
    edited x k v (period*(k+1)+t)=run (run (change x k v) 7306) t := by
  rw [show period*(k+1)+t=date k+(7306+t) by unfold date period;omega,after,run_add]

theorem one (x : Row) (k : Nat) (j : Int) :
    edited x k (!pin x k) (date k) j≠run x (date k) j ↔ j=3379 := by
  rw [edited,if_neg (by omega),Nat.sub_self,run,change,Hub.replace]
  by_cases a : j=3379 <;> simp [a,pin]

theorem altered.later (p : Script) (i : Value) (k : Nat) (v : Bool) (j : Nat) :
    altered p i k v (k+1+j)=state (maps p) (k+1) (out p i k v) j := by
  rw [altered,if_neg (by omega),Nat.add_sub_cancel_left]

theorem Ready.resume (g : Ready x p 0 i) (k : Nat) (v : Bool) :
    Ready (run (change x k v) 7306) p (k+1) (out p i k v) := by
  simpa only [Nat.zero_add,out] using g.force k v

theorem Ready.restored (g : Ready x p 0 i) (k : Nat) (v : Bool) (j : Nat) :
    Ready (edited x k v (period*j)) p j (altered p i k v j) := by
  by_cases l : j≤k
  · rw [altered,if_pos l,edited,if_pos (by unfold date period;omega)]
    simpa only [Nat.zero_add] using g.after j
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤j by omega)
  rw [altered.later,Nat.mul_add period (k+1),later]
  exact (g.resume k v).after n

theorem Ready.pre (g : Ready x p 0 i) (v : Bool) (l : t≤period*(k+1)) :
    edited x k v t sensor=run x t sensor := by
  by_cases d : t<date k
  · rw [edited,if_pos d]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt d)
  rw [Permit.after,run_add]
  exact Contact.same (g.replace k v) (g.contact k) (by unfold date period at l;omega)

theorem Ready.coverEdit (g : Ready x p 0 i) (k : Nat) (v : Bool) :
    Cover (edited x k v) (altered p i k v) where
  hears j u l := by
    by_cases b : j≤k
    · rw [altered,if_pos b,g.pre v (by unfold anchor period;omega)]
      exact g.cover.hears _ _ l
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤j by omega)
    rw [altered.later,show anchor (k+1+m)+u=period*(k+1)+(anchor m+u) by
      unfold anchor period;omega,later]
    exact (g.resume k v).cover.hears _ _ l
  blank j := by
    by_cases b : j≤k
    · rw [g.pre v (by unfold period;omega)]
      exact g.cover.blank _
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤j by omega)
    rw [Nat.mul_add period (k+1),Nat.add_assoc,later]
    exact (g.resume k v).cover.blank _
  shows j e := by
    by_cases b : j≤k
    · rw [edited,if_pos (by unfold anchor date period;omega)]
      rw [altered,if_pos b] at e
      exact g.cover.shows _ e
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤j by omega)
    rw [altered.later] at e
    rw [show anchor (k+1+m)=period*(k+1)+anchor m by unfold anchor period;omega,later]
    exact (g.resume k v).cover.shows _ e

theorem Ready.verticalEdit (g : Ready x p 0 i) (k : Nat) (v : Bool) (t : Nat) :
    heard (edited x k v) t ↔ ∃j,t=anchor j ∧ altered p i k v j=4 :=
  (g.coverEdit k v).vertical _

theorem Ready.spatialEdit (g : Ready x p 0 i) (k : Nat) (v : Bool) (t : Nat) :
    detector.fires (edited x k v t) ↔ ∃j,t=anchor j ∧ altered p i k v j=4 := by
  refine ⟨?_,fun h => (g.coverEdit k v).fires ((g.verticalEdit k v t).mpr h)⟩
  intro b
  by_cases e : t<date k
  · rw [edited,if_pos e] at b
    obtain ⟨j,rfl,d⟩ := (g.spatial t).mp b
    exact ⟨j,rfl,by rw [altered,if_pos (by unfold date anchor period at e;omega),d]⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [Permit.after] at b
  apply (g.verticalEdit k v _).mp
  intro z l
  rw [Nat.add_assoc,Permit.after]
  exact confirmed b z l

theorem Ready.difference (g : Ready x p 0 i) (k : Nat) (v : Bool) (t : Nat) :
    edited x k v t sensor≠run x t sensor ↔ t%period=1291 ∧
      decide (altered p i k v (t/period)≠4)≠decide (state (maps p) 0 i (t/period)≠4) := by
  have e : t=period*(t/period)+t%period := (Nat.div_add_mod _ _).symm
  by_cases q : t%period=1291
  · have b : t=mark (t/period) := by rw [q] at e;exact e
    conv => lhs;rw [b,(g.coverEdit k v).pulse,g.cover.pulse]
    rw [and_iff_right q]
  simp [q]
  by_cases a : t≤period*(k+1)
  · exact g.pre v a
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge a)
  have w := g.after (k+1)
  rw [Nat.zero_add] at w
  rw [later,run_add]
  apply Decidable.byContradiction
  intro h
  have z := (((g.resume k v).compare w u).mp h).1
  rw [Nat.mul_add_mod] at q
  exact q z

end Rule30.TagRelay.Permit
