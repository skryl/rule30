import Rule30.HiddenTileIvyGapMark

/-! One earlier stationary sample distinguishes a newly
occupied turn from an uninterrupted string of such turns. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older)
open Twig (Feed Strike state)
open Literal (Mounted)

def riseAt (r : Nat → Row) (s : Int) (t : Nat) :=
  r (t+13) s=false ∧ fires r s (t+period)

variable {r : Nat → Row} {b : Nat → Slot} {f : Feed} {x : Row} {i : Slot}
  {n k d j : Nat}

theorem Schedule.signals (g : Schedule r f n b) : Signals r b := by
  intro q u l
  obtain ⟨v,a,e⟩ := g q
  have p := Flight.sensed (r:=v) a.fly (a.later 23509 (by decide)) u l
  rw [Nat.add_assoc,e _ (by unfold period gate;unfold horizon at l;omega)]
  exact p

theorem Signals.rise (g : Signals r b) (t : Nat) :
    riseAt r probe t ↔ ∃q,t=anchor q+18 ∧ older (b q)=false ∧ older (b (q+1))=true := by
  have h (q : Nat) : r (anchor q+18+13) probe=older (b q) :=
    (g q 31 (by decide)).trans (wave.signal _)
  rw [riseAt,g.decode]
  constructor
  · rintro ⟨a,u,e,z⟩
    cases u with
    | zero => unfold anchor period gate at e;omega
    | succ u =>
      have p : t=anchor u+18 := by unfold anchor period at *;omega
      rw [p,h] at a
      exact ⟨_,p,a,z⟩
  rintro ⟨q,rfl,a,z⟩
  rw [h]
  exact ⟨a,q+1,by unfold anchor period;omega,z⟩

theorem Literal.Mounted.rise (g : Mounted x f i) (t : Nat) :
    riseAt (run x) 0 t ↔ ∃q,t=anchor q+18 ∧
      older (state f 0 i q)=false ∧ older (state f 0 i (q+1))=true := by
  have e := (Literal.Starts.scheduled g).signals.rise t
  simp only [riseAt,fires,trace] at e
  exact e

theorem Literal.Mounted.revisedRise (g : Mounted x f i) (a : occupied x k)
    (v : Strike d j) (t : Nat) :
    riseAt (veto x k d j) 0 t ↔ ∃q,t=anchor q+18 ∧
      older (updated f 0 i k q)=false ∧ older (updated f 0 i k (q+1))=true := by
  have e := (Literal.Starts.filtered g (k:=k) a v).signals.rise t
  simp only [riseAt,fires,editedTrace] at e
  exact e

end Rule30.HiddenTile.Ivy
