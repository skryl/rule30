import Rule30.TagRelayTwinPlate

/-! Detector and head laws on a fixed-background plate, before and
after a single accepted intervention. -/
namespace Rule30.TagRelay.Veto.Twin.Plate
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Pins (date)
open Prefix (event edit)
open Head (triple edited)

def markAt (r s n : Nat) (a b u : Bool) (t : Nat) :=
  ∃m,m<n ∧ t=date m ∧ due r s u m ∧ status r s a b u m
def modified (r s n : Nat) (a b c d : Bool) (k : Nat) (u : Bool) (t : Nat) :=
  ∃m,m<n ∧ t=date m ∧ testAt r s a b c d k u m
def mix (r s n : Nat) (a b c d : Bool) (k m : Nat) :=
  if m≤k then labels r s n a b m else labels r s n c d m

variable {x : Row} {r s n k m t : Nat} {a b c d v u : Bool}

theorem Ready.head (g : Ready x r s n a b) (l : k<n) :
    run x (event k) 1184=Veto.head (Rotor.Front.Pair.Compass.Siren.after (beginAt r s a b) k) := by
  have h := (Stock.Ready.atTurn g (Nat.le_of_lt (by omega : k<n+1))).round (by omega)
  rw [value _ _ _ _ _ (by omega),labels,if_pos (by omega),cards,program,if_pos l] at h
  rw [event,run_add,run_add,←(trace _ _ _ _ _).1]
  exact (localGate r s k).pin (y:=Stock.tape (cards r s n) (n+1) (k+1)) h

theorem Ready.noStart (g : Ready x r s n a b) (l : t<78) : ¬found x t := by
  apply Pins.early (i:=triple a b true) _ _ l
  · intro j v
    have z := (Stock.Ready.history g).hears (Nat.zero_le _) j (Or.inl v)
    rw [←run_add,←Nat.add_assoc,show 78+anchor 0=1043 by decide] at z
    exact z
  have z := Stock.Ready.blank g (Nat.zero_le _)
  rw [←run_add] at z
  exact z

theorem Ready.both (g : Ready x r s n a b) (u : Bool) (t : Nat) :
    ((alarm u).fires (run x t) ↔ markAt r s n a b u t) ∧
    (heard u x t ↔ markAt r s n a b u t) := by
  by_cases l : t<78
  · have w : ¬markAt r s n a b u t := by
      rintro ⟨_,_,rfl,_⟩;unfold date at l;omega
    exact ⟨iff_of_false (fun h => g.noStart l (confirmed (Scope.short h))) w,
      iff_of_false (fun h => g.noStart l (Scope.quick h)) w⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have f := alarms (Stock.Ready.history g)
    (by rw [value _ _ _ _ _ (by omega)];exact reset _ _ _ _ _) (Stock.Ready.spatial g) u j
  have q : heard u x (78+j) ↔ columnWord u (run (run x 78)) j := by
    simp only [heard,Scope.heard,columnWord,Nat.add_assoc,run_add]
  rw [q,run_add,f.1,f.2,and_self]
  apply exists_congr
  intro m
  by_cases b : m<n
  · rw [value _ _ _ _ _ (by omega),labels,if_pos (by omega),date,Nat.add_left_cancel_iff]
    by_cases e : due r s u m
    · rw [relevant _ _ e]
    simp [e]
  simp [b]

theorem Ready.cross (g : Ready x r s n a b) (e : Enabled r s a b k v c d) (l : k<n) :
    Stock.Change (run x 78) (cards r s n) (n+1) (triple a b true) k 66987
      (Stock.latch (run x 78) k v) (mix r s n a b c d k) := by
  have h := (Stock.Ready.atTurn g (by omega : k≤n+1)).round (by omega)
  rw [value _ _ _ _ _ (by omega),labels,if_pos (by omega),cards,program,if_pos l] at h
  have q := e (y:=Stock.tape (cards r s n) (n+1) (k+1)) h
  refine ⟨g,by omega,by decide,?_,?_,?_,?_⟩
  · intro m z;rw [mix,if_pos z,value _ _ _ _ _ (by omega)]
  · intro m z h
    rw [mix,if_neg (by omega),mix,if_neg (by omega),labels_next _ _ _ _ _ (by omega)]
  · rw [mix,if_neg (by omega),labels,if_pos (by omega),Stock.latch,run_add (run x 78)]
    exact q.1
  rw [Stock.latch,run_add (run x 78)]
  exact q.2

theorem Ready.changed (g : Ready x r s n a b) (e : Enabled r s a b k v c d)
    (l : k<n) (u : Bool) (t : Nat) :
    ((alarm u).fires (edit x k v t) ↔ modified r s n a b c d k u t) ∧
    (columnWord u (edit x k v) t ↔ modified r s n a b c d k u t) := by
  by_cases early : t<78
  · have w : ¬modified r s n a b c d k u t := by
      rintro ⟨_,_,rfl,_⟩;unfold date at early;omega
    refine ⟨iff_of_false ?_ w,iff_of_false ?_ w⟩
    · rw [edit,if_pos (by unfold event;omega)]
      exact fun h => g.noStart early (confirmed (Scope.short h))
    intro h
    apply g.noStart early
    intro i z
    have q := h i (by omega)
    rw [edit,if_pos (by unfold event;omega)] at q
    exact q.trans (confirmed (Scope.ref (target u)).shows i z)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
  have z := g.cross @e l
  have f := alarms z.history (by rw [mix,if_neg (by omega)];exact reset _ _ _ _ _) z.spatial u j
  have h : columnWord u (edit x k v) (78+j) ↔ columnWord u (edited (run x 78) k v) j := by
    simp only [columnWord,Nat.add_assoc,Prefix.shifted]
  rw [h,Prefix.shifted,edited,f.1,f.2,and_self]
  apply exists_congr
  intro m
  by_cases w : m<n
  · rw [mix,testAt,date,Nat.add_left_cancel_iff]
    by_cases y : due r s u m
    · split <;> rw [labels,if_pos (by omega),relevant _ _ y]
    simp [y]
  simp [w]

end Rule30.TagRelay.Veto.Twin.Plate
