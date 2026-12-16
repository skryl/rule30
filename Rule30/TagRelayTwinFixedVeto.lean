import Rule30.TagRelayTwinFixed

/-! The fixed plate has room for a genuine late renewal veto.
When four more active turns remain the empty detector reports
exactly on the fourth one and every later phase-one turn. -/
namespace Rule30.TagRelay.Veto.Twin.Plate
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Pins (date)
open Prefix (edit event)

variable {x : Row} {r s n k : Nat} {a b c d v u : Bool}

theorem replacement (l : k<done r s) (t : Nat) :
    modified r s n a b c d k u t ↔ markAt r s n c d u t := by
  simp only [modified,markAt,testAt]
  apply exists_congr
  intro m
  by_cases w : due r s u m
  · have h := w.1
    rw [if_neg (by omega)]
  simp [w]

theorem Ready.substitute (g : Ready x r s n a b) (e : Enabled r s a b k v c d)
    (l : k<done r s) (h : done r s≤n) (u : Bool) (t : Nat) :
    ((alarm u).fires (edit x k v t) ↔ markAt r s n c d u t) ∧
    (columnWord u (edit x k v) t ↔ markAt r s n c d u t) := by
  have z := g.changed @e (by omega) u t
  rwa [replacement l] at z

theorem Ready.veto (g : Ready x r s n (!b) b) (j : Nat) (l : renew r s j<n) (t : Nat) :
    let k := renew r s j
    let w := edit x k false
    run x (event k) 1184=true ∧ ¬(alarm true).fires (run x t) ∧
    ((alarm true).fires (w t) ↔ ∃m,k+4+5*m<n ∧ t=date (k+4+5*m)) ∧
    ((alarm false).fires (w t) ↔ ∃m,m≤j ∧ t=date (done r s+5*m) ∧ b=true) ∧
    ∀u,columnWord u w t ↔ (alarm u).fires (w t) := by
  have z := g.changed (@late r s j b) l
  refine ⟨(g.head l).trans ?_,?_,(z true t).1.trans ?_,(z false t).1.trans ?_,
    fun u => (z u t).2.trans (z u t).1.symm⟩
  · rw [(renewal _ _ _ _).1];rfl
  · intro v
    obtain ⟨m,_,_,_,h⟩ := (g.both true t).1.mp v
    have w := ((exactEmpty r s (!b) b m).mp h).1
    cases b <;> contradiction
  · constructor
    · rintro ⟨m,h,rfl,e⟩
      obtain ⟨i,w⟩ := (lateEmpty r s j b _).mp ⟨_,rfl,e⟩
      exact ⟨i,by unfold date anchor period at w;omega,w⟩
    rintro ⟨m,h,rfl⟩
    obtain ⟨k,w,e⟩ := (lateEmpty r s j b _).mpr ⟨m,rfl⟩
    exact ⟨k,by unfold date anchor period at w;omega,w,e⟩
  rw [←lateMarked r s j b]
  constructor
  · rintro ⟨m,_,v,e⟩;exact ⟨m,v,e⟩
  rintro ⟨m,v,e⟩
  have w : m≤renew r s j := by
    have f := e.2
    by_cases b : m≤renew r s j
    · exact b
    simp [b,status,alert] at f
  exact ⟨m,by omega,v,e⟩

end Rule30.TagRelay.Veto.Twin.Plate
