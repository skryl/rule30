import Rule30.HiddenTileIvyInterval

/-! A four-sample test for every empty slot, and a fifth
sample to require a fresh drop. Neither uses the control
period, a starting phase or the number of turns. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Feed Strike state)
open Literal (Mounted Starts)

def landing (r : Nat → Row) (t : Nat) := r t 0=true ∧ beats r 164 (t+period)
variable {r s : Nat → Row} {b : Nat → Slot} {f : Feed} {x : Row} {i : Slot}
  {n k d j : Nat}

theorem Schedule.landing (g : Schedule r f n b) (a : ∀v,r v probe=s v 0) (t : Nat) :
    Ivy.landing s t ↔ ∃k,t=anchor k+164 ∧ b k≠0 ∧ b (k+1)=0 := by
  have e (k : Nat) : s (anchor k+164) 0=true ↔ b k≠0 := by
    rw [←a,anchor,g.signals _ _ (by decide)]
    exact (by decide +kernel : ∀i : Slot,wave i 164=true ↔ i≠0) _
  rw [Ivy.landing,(g.edges a).empty]
  constructor
  · rintro ⟨h,k,c,l⟩
    cases k with
    | zero => unfold anchor gate period at c;omega
    | succ k =>
      have z : t=anchor k+164 := by unfold anchor period at *;omega
      exact ⟨k,z,(e k).mp (z ▸ h),l⟩
  rintro ⟨k,rfl,h,c⟩
  exact ⟨(e k).mpr h,k+1,by unfold anchor period;omega,c⟩

theorem Ready.beats (g : Ready x f i) (t : Nat) :
    Ivy.beats (run x) 164 t ↔ ∃q,t=anchor q+164 ∧ state f 0 i q=0 :=
  ((Aligned.schedule g).edges (trace x)).empty t

theorem Ready.landing (g : Ready x f i) (t : Nat) :
    Ivy.landing (run x) t ↔ ∃q,t=anchor q+164 ∧ state f 0 i q≠0 ∧ state f 0 i (q+1)=0 :=
  (Aligned.schedule g).landing (trace x) t

theorem Ready.editedLanding (g : Ready x f i) (h : occupied x k) (v : Strike d j) (t : Nat) :
    Ivy.landing (veto x k d j) t ↔
      ∃q,t=anchor q+164 ∧ updated f 0 i k q≠0 ∧ updated f 0 i k (q+1)=0 :=
  (Aligned.filteredSchedule g (k:=k) h v).landing (editedTrace x k d j) t

theorem Literal.Mounted.beats (g : Literal.Mounted x f i) (t : Nat) :
    Ivy.beats (run x) 164 t ↔ ∃q,t=anchor q+164 ∧ state f 0 i q=0 :=
  ((Starts.scheduled g).edges (trace x)).empty t

theorem Literal.Mounted.landing (g : Literal.Mounted x f i) (t : Nat) :
    Ivy.landing (run x) t ↔ ∃q,t=anchor q+164 ∧ state f 0 i q≠0 ∧ state f 0 i (q+1)=0 :=
  (Starts.scheduled g).landing (trace x) t

theorem Literal.Mounted.editedLanding (g : Literal.Mounted x f i) (h : occupied x k) (v : Strike d j) (t : Nat) :
    Ivy.landing (veto x k d j) t ↔
      ∃q,t=anchor q+164 ∧ updated f 0 i k q≠0 ∧ updated f 0 i k (q+1)=0 :=
  (Starts.filtered g (k:=k) h v).landing (editedTrace x k d j) t

end Rule30.HiddenTile.Ivy
