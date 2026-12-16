import Rule30.TagRelayTwinSwitch

/-! Both fixed words are exact after a real edit, including every
window straddling the changed pin or the initial 78 ticks. -/
namespace Rule30.TagRelay.Veto.Twin
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Pins (date)
open Head (edited)
open Head.Stream (column launch)

def testAt (r s : Nat) (a b c d : Bool) (k : Nat) (u : Bool) (m : Nat) :=
  due r s u m ∧ (if m≤k then status r s a b u m else status r s c d u m)
def revised (r s : Nat) (a b c d : Bool) (k : Nat) (u : Bool) (t : Nat) :=
  ∃m,t=date m ∧ testAt r s a b c d k u m
def columnWord (u : Bool) (w : Permit.Trace) (t : Nat) :=
  ∀j,j<67719 → w (t+j) sensor=run (Scope.reference (target u)) (965+j) sensor

variable {x : Row} {r s k m t : Nat} {a b c d v u : Bool}

theorem label_test (r s : Nat) (a b c d : Bool) (k : Nat) (u : Bool) (m : Nat) :
    labelAt r s a b c d k m=4 ∧ script r s m=target u ↔ testAt r s a b c d k u m := by
  rw [labelAt,testAt]
  split <;> rw [selected]

theorem Changed.short (g : Changed x r s a b k v c d) (h : detector.fires (edited x k v t)) :
    ∃m,t=anchor m ∧ labelAt r s a b c d k m=4 := by
  by_cases b : t<period*k+66987
  · rw [edited,Stock.edit,if_pos b] at h
    obtain ⟨m,rfl,e⟩ := (Radix.Station.Ready.spatial g.loaded _).mp h
    rw [stateAt] at e
    exact ⟨m,rfl,by rw [labelAt,if_pos (by unfold anchor period at *;omega),e]⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  rw [edited,Stock.edit.after] at h
  apply (g.cover.vertical _).mp
  intro m l
  rw [Nat.add_assoc,edited,Stock.edit.after]
  exact confirmed h m l

theorem Changed.spatial (g : Changed x r s a b k v c d) (u : Bool) (t : Nat) :
    (alarm u).fires (edited x k v t) ↔ ∃m,t=anchor m ∧ testAt r s a b c d k u m := by
  constructor
  · intro h
    obtain ⟨m,rfl,e⟩ := g.short (Scope.short h)
    have w := (g.stage m).round
    rw [e] at w
    rw [Head.Stream.launch] at h
    exact ⟨m,rfl,(label_test _ _ _ _ _ _ _ _ _).mp
      ⟨e,isolated r s u _ (Scope.window_map w h)⟩⟩
  rintro ⟨m,rfl,q⟩
  obtain ⟨e,h⟩ := (label_test _ _ _ _ _ _ _ _ _).mpr q
  have w := (g.stage m).round
  rw [e,h] at w
  rw [Head.Stream.launch]
  exact Scope.show_window w

theorem Changed.temporal (g : Changed x r s a b k v c d) (u : Bool) (t : Nat) :
    columnWord u (edited x k v) t ↔ ∃m,t=anchor m ∧ testAt r s a b c d k u m := by
  constructor
  · intro h
    have z : Permit.heard (edited x k v) t := fun j l =>
      (h j (by omega)).trans (confirmed (Scope.ref (target u)).shows j l)
    obtain ⟨m,rfl,e⟩ := (g.cover.vertical _).mp z
    have w := (g.stage m).round
    rw [e] at w
    have q : heard u (edited x k v (period*m)) 965 := by
      intro j l
      rw [←column _ _ _ _ _ (by omega),←Nat.add_assoc]
      exact h j l
    exact ⟨m,rfl,(label_test _ _ _ _ _ _ _ _ _).mp
      ⟨e,isolated r s u _ (Scope.heard_map w q)⟩⟩
  rintro ⟨m,rfl,q⟩ j l
  obtain ⟨e,h⟩ := (label_test _ _ _ _ _ _ _ _ _).mpr q
  have w := (g.stage m).round
  rw [e,h] at w
  rw [anchor,Nat.add_assoc,column _ _ _ _ _ (by omega)]
  exact Scope.show_temporal w j l

theorem Ready.changed (g : Ready x r s a b) (e : Enabled r s a b k v c d) (u : Bool) (t : Nat) :
    let w := Prefix.edit x k v
    ((alarm u).fires (w t) ↔ revised r s a b c d k u t) ∧
    (columnWord u w t ↔ revised r s a b c d k u t) := by
  by_cases l : t<78
  · have f : ¬revised r s a b c d k u t := by
      rintro ⟨_,rfl,_⟩;unfold date at l;omega
    refine ⟨iff_of_false ?_ f,iff_of_false ?_ f⟩
    · rw [Prefix.edit,if_pos (by unfold Prefix.event;omega)]
      exact fun h => g.early l (confirmed (Scope.short h))
    intro h
    apply g.early l
    intro i z
    have q := h i (by omega)
    rw [Prefix.edit,if_pos (by unfold Prefix.event;omega)] at q
    exact q.trans (confirmed (Scope.ref (target u)).shows i z)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have z := g.join @e
  have h : columnWord u (Prefix.edit x k v) (78+w) ↔ columnWord u (edited (run x 78) k v) w := by
    simp only [columnWord,Nat.add_assoc,Prefix.shifted]
  simp only [h,Prefix.shifted,z.spatial,z.temporal,revised,date,Nat.add_left_cancel_iff,and_self]

end Rule30.TagRelay.Veto.Twin
