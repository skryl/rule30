import Rule30.DoubleRelayBobbinTrackPostBellSource

/-! A common sequence of site-15 tests independent of the source
and its input. The number of tests available per trial grows.
The schedule is still external, and the limit uses an unbounded
prepared western side. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open TrackTriplet (stream)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def trial (n : Nat) := rank n-20
def detected (x : Row) (n m : Nat) := run x (probe n m) 15=true

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem rankPhase (n : Nat) :
    trial n+20=rank n ∧ (trial n+20)%40=n%40 ∧ 8*n≤trial n := by
  have := position n
  unfold trial;omega

theorem exact (n m : Nat) (a : offset P w≤n) (l : m≤n) :
    detected (row h) n m ↔ Triple (Latch.initial P w) (trial n) := by
  have v := delivered h (n-offset P w)
  rw [index,Nat.add_sub_of_le a] at v
  have e := (rankPhase n).1
  rw [detected,v.heads _ l,Resume.prior,←e,Nat.add_sub_cancel,
    show trial n+20-10=trial n+10 by omega,Bool.and_eq_true,Bool.and_eq_true,
    TrackTriplet.high,TrackTriplet.high,TrackTriplet.high,and_assoc]
  rfl

theorem quiet (g : ¬H) (n : Nat) (a : offset P w≤n) (m : Nat) (l : m≤n) :
    run (row h) (probe n m) 15=false := by
  apply Bool.eq_false_iff.mpr
  exact fun v => g (h.explicit.mp ⟨_,(exact h n m a l).mp v⟩)

theorem rolling (g : H) :
    ∃j,∀n,offset P w+j≤n → ∀m≤n,(detected (row h) n m ↔ n%40=(j+20)%40) := by
  obtain ⟨j,u⟩ := h.arrival.mpr g
  refine ⟨j,?_⟩
  intro n v m l
  have s := rankPhase n
  have b := (u (fun _ => 0) (trial n-j)).2
  rw [Latch.physical_alarm,Nat.add_sub_of_le (by omega)] at b
  rw [exact h n m (by omega) l,b];omega

theorem late (cut : Nat) :
    (∃n≥offset P w+cut,∀m≤n,detected (row h) n m) ↔ H := by
  constructor
  · rintro ⟨n,l,f⟩
    exact h.explicit.mp ⟨_,(exact h n n (by omega) (Nat.le_refl _)).mp (f n (Nat.le_refl _))⟩
  intro g
  obtain ⟨j,p⟩ := rolling h g
  refine ⟨40*(offset P w+cut)+j+20,by omega,?_⟩
  exact fun m l => (p _ (by omega) m l).mpr (by omega)

/-- The observer can pick any one probe in each trial, even the
last, using no information about the input lengths. -/
theorem detect (choose : Nat → Nat) (l : ∀n,choose n≤n) :
    (∀cut,∃n≥cut,detected (row h) n (choose n)) ↔ H := by
  constructor
  · intro f
    obtain ⟨n,a,u⟩ := f (offset P w)
    exact h.explicit.mp ⟨_,(exact h n _ a (l _)).mp u⟩
  intro g cut
  obtain ⟨n,a,r⟩ := (late h cut).mpr g
  exact ⟨n,by omega,r _ (l _)⟩

theorem schedule (n m k : Nat) (l : m≤n) : probe n m<probe (n+1) k := by
  have := (limits n m l).2
  have := spacing n
  have := after (n+1) k
  unfold bound at *;omega

namespace Script
open Latch.Script (word correct)
variable {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r))

theorem universal :
    (∀cut,∃n≥cut,run (row (correct p s)) (probe n 0) 15=true) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  detect (correct p s) (fun _ => 0) (fun _ => Nat.zero_le _)

theorem attempts :
    (∃n≥offset Latch.Script.P (word p s),∀m≤n,run (row (correct p s)) (probe n m) 15=true)
      ↔ Halts (Two.step p) (Two.stopped p) s := by
  have e := late (correct p s) 0
  rw [Nat.add_zero] at e
  exact e

end Script
end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
