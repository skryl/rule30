import Rule30.TagRelayApexTagLatch

/-! The stationary beacon stays exact across the single-site intervention,
even for windows that start before the edit and end after the return. -/
namespace Rule30.TagRelay.Apex.Tag.Latch
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Recurrent (toggle)

variable {x : Row} {b : Bool} {m t : Nat}

def force (x : Row) (v : Bool) : Row := fun j => if j=168 then v else x j

/-- On the two closed orbits the generated bit is sufficient to select
the next queue, even if that site is independently forced. -/
theorem selects (g : Prepared x (label b)) (m : Nat) (v : Bool) :
    Prepared (run (force (run x (date m)) v) 388) (label (!v)) := by
  have h := switch g m
  by_cases p : v=(!b)
  · have e : force (run x (date m)) v=run x (date m) := by
      funext j
      rw [force]
      split
      · subst j; exact p.trans h.1.symm
      rfl
    rw [e,←run_add,duration,p,Bool.not_not]
    exact cycles g (m+1)
  have e : force (run x (date m)) v=edit x m := by
    funext j
    rw [force,edit,toggle]
    split
    · subst j
      rw [h.1]
      cases b <;> cases v <;> simp_all
    rfl
  rw [e,show v=b by cases b <;> cases v <;> simp_all]
  exact h.2

/-- The unedited source bit can be read at the next marker and at
all later visits. -/
theorem relayed (g : Prepared x (label b)) (m n : Nat) :
    run x (date m) 168=run x (next m+17380*n+2115) sensor :=
  (switch g m).1.trans (marked g m n).1.symm

/-- The intervention occurs at the stated tick. All earlier rows,
including the initial encoding, stay fixed. -/
def trial (x : Row) (m t : Nat) : Row :=
  if t<date m then run x t else run (edit x m) (t-date m)

theorem at_date (x : Row) (m : Nat) (j : Int) :
    trial x m (date m) j ≠ run x (date m) j ↔ j=168 := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,single]

theorem after (x : Row) (m s : Nat) :
    trial x m (next m+s)=run (resume x m) s := by
  rw [trial,←duration,if_neg (by omega),show date m+388+s-date m=388+s by omega,
    run_add,resume]

private theorem before (x : Row) (l : t<next m) :
    trial x m t sensor=run x t sensor := by
  rw [trial]
  split
  · rfl
  rename_i a
  conv => rhs;rw [show t=date m+(t-date m) by omega,run_add]
  apply light_cone
  intro j _ u
  have d := duration m
  unfold sensor at u
  rw [edit,toggle,if_neg (by omega)]

theorem difference (g : Prepared x (label b)) (m t : Nat) :
    trial x m t sensor ≠ run x t sensor ↔
      ∃n,t=next m+17380*n+2115 := by
  by_cases l : t<next m
  · rw [before x l]
    simp only [ne_eq,not_true_eq_false,false_iff]
    rintro ⟨n,a⟩
    omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have a : Prepared (run x (next m)) (label b) := cycles g (m+1)
  rw [after,run_add,Tag.trace (switch g m).2 a]
  simp only [visit,empty_iff,ne_eq,Nat.add_assoc,Nat.add_left_cancel_iff]
  cases b <;> simp

def test (dense : Bool) (v : Nat → Row) (t : Nat) :=
  ∀j,j<Beacon.width false → Beacon.needed false dense j →
    v (t+j) sensor=Beacon.word j

private theorem blank (g : Prepared x (label b)) : Beacon.Blank x := by
  have a := (Beacon.frame g regular 0).blank
  rw [Stream.clock,run] at a
  exact a

private theorem early (g : Prepared x (label b)) (dense : Bool) (l : t<next m) :
    test dense (trial x m) t ↔ Beacon.found false dense x t := by
  by_cases d : next m≤t+Beacon.distanceMax false
  · have a : Beacon.Blank (run x (next m)) := blank (cycles g (m+1))
    have c : Beacon.Blank (resume x m) := blank (switch g m).2
    obtain ⟨j,u,v,w⟩ := Beacon.cover false (next m-t) (by omega) (by omega)
    have r := Beacon.high false j u
    have e : t+j=next m+(t+j-next m) := by omega
    constructor
    · intro h
      have q := (h _ r.1 (Or.inr (Or.inr u))).trans r.2
      rw [e,after,c _ (by omega) (by omega)] at q
      contradiction
    intro h
    exact False.elim (Beacon.gap h l d (fun j p q => by rw [run_add];exact a j p q))
  have e (j : Nat) (u : j<Beacon.width false) :
      trial x m (t+j) sensor=run x (t+j) sensor := by
    apply Decidable.byContradiction
    intro q
    obtain ⟨n,h⟩ := (difference g m _).mp q
    unfold Beacon.distanceMax at d
    unfold Beacon.width at u
    simp only [Bool.false_eq_true,if_false] at d u
    omega
  constructor
  · intro h j u v
    rw [←e _ u]
    exact h j u v
  intro h j u v
  rw [e _ u]
  exact h j u v

/-- No extra matches in the seam. This reads a fixed site with
either sixteen probes or the complete 3,286-tick word. -/
theorem detected (g : Prepared x (label b)) (dense : Bool) (m t : Nat) :
    test dense (trial x m) t ↔
      if t<next m then b=false ∧ ∃n,t=17380*n+2109
      else b=true ∧ ∃n,t=next m+17380*n+2109 := by
  by_cases l : t<next m
  · rw [if_pos l,early g dense l,detector g]
  rw [if_neg l]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have e : test dense (trial x m) (next m+u) ↔
      Beacon.found false dense (resume x m) u := by
    unfold test Beacon.found
    simp only [Nat.add_assoc,after]
  rw [e,detector (switch g m).2]
  simp only [Nat.add_assoc,Nat.add_left_cancel_iff]
  cases b <;> simp

end Rule30.TagRelay.Apex.Tag.Latch
