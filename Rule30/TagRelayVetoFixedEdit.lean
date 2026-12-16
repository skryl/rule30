import Rule30.TagRelayVetoSwitch

/-! The edit is applied on the actual board, with its 78-tick
startup, at the physical pin in spacetime. All earlier sensor samples
remain part of the history, including windows overlapping startup. -/
namespace Rule30.TagRelay.Veto.Prefix
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Rotor.Front.Pair.Compass.Siren (after)
open Pins (date)
open Serial (finalDetector)
open QueueVeto (trial)

def event (k : Nat) := 78+(period*k+66987)
def edit (x : Row) (k : Nat) (v : Bool) (t : Nat) :=
  if t<event k then run x t else run (Hub.replace (run x (event k)) 1184 v) (t-event k)

def revised (r s n : Nat) (a b c d : Bool) (k t : Nat) :=
  ∃m,m≤n ∧ t=date m ∧ trial r s<m ∧ (if m≤k then alert a b else alert c d)=true

variable {x : Row} {r s n k m t : Nat} {a b v c d : Bool} {j : Int}

theorem shifted (x : Row) (k : Nat) (v : Bool) (t : Nat) :
    edit x k v (78+t)=Head.edited (run x 78) k v t := by
  simp only [edit,event,Head.edited,Stock.edit,Stock.latch,Nat.add_lt_add_iff_left,
    Nat.add_sub_add_left,run_add x 78]

theorem single (x : Row) (k : Nat) (j : Int) :
    edit x k (!(run x (event k) 1184)) (event k) j≠run x (event k) j ↔ j=1184 := by
  rw [event,shifted,run_add x 78]
  exact Head.one _ _ _

theorem editCone (r s n : Nat) (a b : Bool) (k : Nat) (v : Bool) (t : Nat)
    (l : reach n≤j-↑t) :
    edit (board r s n a b) k v t j=edit (Pins.board r s a b) k v t j := by
  rw [edit,edit]
  split
  · exact cone _ _ _ _ _ _ l
  apply light_cone
  intro i h _
  rw [Hub.replace,Hub.replace,cone r s n a b _ (by omega)]

theorem Ready.future (g : Ready x r s n a b) (e : Enabled r s a b k v c d)
    (l : k<m) (z : m<n) :
    edit x k v (event m) 1184=head (after (beginAt r s c d) m) := by
  have h := ((g.changed e (by omega)).stage (Nat.le_of_lt z)).round z
  rw [track,if_neg (by omega)] at h
  rw [event,shifted,Head.edited,Stock.edit.post _ _ (by unfold period;omega),←(trace _ _ _ _ _).1]
  exact (gate r s m).pin (y:=Stock.tape (script r s) n (m+1)) h

theorem Ready.noStart (g : Ready x r s n a b) (k : Nat) (v : Bool) (l : t<78) :
    ¬Permit.heard (edit x k v) t := by
  intro h
  apply g.early l
  intro u j
  rw [←show edit x k v (t+u)=run x (t+u) by rw [edit,if_pos (by unfold event;omega)]]
  exact h u j

private theorem revisedAt (r s n : Nat) (a b c d : Bool) (k u : Nat) :
    Stock.marked n (track r s a b c d k) u ↔ revised r s n a b c d k (78+u) := by
  apply exists_congr
  intro m
  rw [date,Nat.add_left_cancel_iff,track]
  split <;> rw [flagged]

theorem Ready.shortEdit (g : Ready x r s n a b) (e : Enabled r s a b k v c d)
    (l : k<n) (t : Nat) :
    (detector.fires (edit x k v t) ↔ revised r s n a b c d k t) ∧
    (Permit.heard (edit x k v) t ↔ revised r s n a b c d k t) := by
  by_cases h : t<78
  · have f : ¬revised r s n a b c d k t := by
      rintro ⟨_,_,rfl,_⟩;unfold date at h;omega
    rw [edit,if_pos (by unfold event;omega)]
    exact ⟨iff_of_false (fun q => g.early h (confirmed q)) f,iff_of_false (g.noStart k v h) f⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  have z := g.changed e l
  have w : Permit.heard (edit x k v) (78+u) ↔
      Permit.heard (Head.edited (run x 78) k v) u := by
    simp only [Permit.heard,Nat.add_assoc,shifted]
  rw [w,shifted,Head.edited,z.spatial,z.history.vertical,revisedAt,and_self]

theorem Ready.lastEdit (g : Ready x r s n a b) (e : Enabled r s a b k v c d)
    (l : k<n) (z : done r s≤n) (t : Nat) :
    (finalDetector.fires (edit x k v t) ↔ t=date n ∧ alert c d=true) ∧
    (Stock.long (edit x k v) t ↔ t=date n ∧ alert c d=true) := by
  by_cases h : t<78
  · have f : ¬(t=date n ∧ alert c d=true) := by
      rintro ⟨rfl,_⟩;unfold date at h;omega
    rw [edit,if_pos (by unfold event;omega)]
    refine ⟨iff_of_false ?_ f,iff_of_false ?_ f⟩
    · exact fun q => g.early h (fun i u => Serial.finalConfirmed q i (by omega))
    exact fun q => g.noStart k v h (fun i u => q i (by omega))
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  have w : Stock.long (edit x k v) (78+u) ↔
      Stock.long (Head.edited (run x 78) k v) u := by
    simp only [Stock.long,Nat.add_assoc,shifted]
  have q := g.changed e l
  rw [w,shifted,Head.edited,q.finalSpatial,q.history.finalVertical,track,
    if_neg (by omega),flagged,and_iff_right (show trial r s<n from z),date,
    Nat.add_left_cancel_iff,and_self]

end Rule30.TagRelay.Veto.Prefix
