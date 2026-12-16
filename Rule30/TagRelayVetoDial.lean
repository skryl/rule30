import Rule30.TagRelayVetoEffect
import Rule30.TagRelayDialStation

/-! Exact observation complexity for the exchanged tapes. One block
of P consecutive samples at the sensor distinguishes any quiet history
from any post-deletion marked history, with neither phase supplied.
For each shorter length a pair of identical blocks is realized. -/
namespace Rule30.TagRelay.Veto
open HiddenTile.Holly HiddenTile.Holly.Home
open QueueVeto (trial)
open Dial (high block within index column)

variable {x y : Row} {r s z d n : Nat} {a b : Bool}

theorem dial (g : Loaded (run x d) r s a b) (l : d≤16454) (z : Nat) :
    high (block (run x) z) ↔ trial r s<index d z ∧ alert a b=true := by
  rw [Dial.stream g l,stateAt,flagged]

theorem reader (g : Loaded (run x d) r s a b) (l : d≤16454) (z : Nat)
    (e : d+endTime r s≤z) :
    high (block (run x) z) ↔ Halts CTS.next QueueVeto.p.marked (beginAt r s a b) := by
  rw [dial g l,source_iff,and_iff_right (by unfold endTime done index period at *;omega)]

theorem apart {r' s' d' : Nat} {a' b' : Bool}
    (g : Loaded (run x d) r s a b) (h : Loaded (run y d') r' s' a' b')
    (l : d≤16454) (l' : d'≤16454) (u : alert a b=false) (v : alert a' b'=true)
    (i j : Nat) (w : d'+endTime r' s'≤j) :
    ∃m,m<period ∧ run x (i+m) sensor≠run y (j+m) sensor := by
  apply Classical.byContradiction
  intro q
  have s : block (run x) i=block (run y) j := by
    funext m
    exact Classical.byContradiction (fun e => q ⟨m.val,m.isLt,e⟩)
  have z := (reader h l' j w).mpr ((source_iff _ _ _ _).mpr v)
  rw [←s,dial g l,u] at z
  exact Bool.false_ne_true z.2

def samples (x : Row) (z n : Nat) (i : Fin n) := run x (z+i.val) sensor

def resolves (n : Nat) :=
  ∃f : (Fin n → Bool) → Prop,∀r s a b z,78+endTime r s≤z →
    (f (samples (Pins.board r s a b) z n) ↔ Halts CTS.next QueueVeto.p.marked (beginAt r s a b))

theorem matchBelow (r s n : Nat) (h : n<period) :
    let z := 78+(mark (done r s)+1)
    78+endTime r s≤z ∧
    samples (Pins.board r s true false) z n=samples (Pins.board r s false true) z n := by
  refine ⟨by unfold endTime mark;omega,?_⟩
  funext i
  rw [samples,samples,Nat.add_assoc 78,run_add _ 78,run_add _ 78]
  apply Classical.byContradiction
  intro e
  obtain ⟨m,_,w⟩ := (differs (Pins.loaded r s true false) (Pins.loaded r s false true) _).mp e
  have t := i.isLt
  unfold mark period at *
  omega

theorem minimum (n : Nat) : resolves n ↔ period≤n := by
  constructor
  · rintro ⟨f,h⟩
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨w,e⟩ := matchBelow 0 0 n l
    have u := h 0 0 true false _ w
    have v := h 0 0 false true _ w
    rw [source_iff,e,v,source_iff] at u
    exact Bool.false_ne_true (u.mp rfl)
  intro h
  refine ⟨fun a => high (fun i => a ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩),?_⟩
  exact fun r s a b z e => reader (Pins.loaded r s a b) (by decide) z e

namespace Prefix

variable {c f v : Bool} {k : Nat}

theorem Ready.dial (g : Ready x r s n a b) (z : Nat) (h : within 78 n z) :
    high (block (run x) z) ↔ trial r s<index 78 z ∧ alert a b=true := by
  have q : Dial.Segment (column (run x)) _ 78 n :=
    Dial.finite (Stock.Ready.history g) (run_add x 78)
  rw [block,q.recover (by decide) h,labels,flagged]

theorem Ready.editDial (g : Ready x r s n a b) (e : Enabled r s a b k v c f)
    (l : k<n) (z : Nat) (h : within 78 n z) :
    high (block (edit x k v) z) ↔
      trial r s<index 78 z ∧ (if index 78 z≤k then alert a b else alert c f)=true := by
  have q : Dial.Segment (column (edit x k v)) _ 78 n :=
    Dial.finite (g.changed e l).history (shifted x k v)
  rw [block,q.recover (by decide) h,track]
  split <;> rw [flagged]

theorem fixedReader (r s q : Nat) (a b : Bool) (z : Nat)
    (l : 78+endTime r s≤z) (u : z≤78+endTime r s+period*q+902) :
    high (block (run ((encode q).row (seed r s a b))) z) ↔
      Halts CTS.next QueueVeto.p.marked (beginAt r s a b) := by
  rw [actual,(installed _ _ _ _ _).dial _ (by unfold within endTime period at *;omega),
    source_iff,and_iff_right (by unfold endTime done index period at *;omega)]

theorem minimumFixed (n : Nat) :
    (∃f : (Fin n → Bool) → Prop,∀r s q a b z,
      78+endTime r s≤z → z≤78+endTime r s+period*q+902 →
      (f (samples ((encode q).row (seed r s a b)) z n) ↔
        Halts CTS.next QueueVeto.p.marked (beginAt r s a b))) ↔ period≤n := by
  constructor
  · rintro ⟨f,h⟩
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨w,e⟩ := matchBelow 0 0 n l
    let z := 78+(mark (done 0 0)+1)
    have u : z≤78+endTime 0 0+period*2+902 := by unfold z endTime mark period;omega
    have m (a b : Bool) :
        samples ((encode 2).row (seed 0 0 a b)) z n=samples (Pins.board 0 0 a b) z n := by
      rw [actual]
      funext i
      have t := i.isLt
      exact cone _ _ _ _ _ _ (by unfold reach z mark sensor period at *;omega)
    have c := h 0 0 2 true false z w u
    have d := h 0 0 2 false true z w u
    rw [source_iff,m] at c d
    rw [e] at c
    exact Bool.false_ne_true (c.mp (d.mpr rfl))
  intro h
  refine ⟨fun a => high (fun i => a ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩),?_⟩
  exact fixedReader

end Prefix
end Rule30.TagRelay.Veto
