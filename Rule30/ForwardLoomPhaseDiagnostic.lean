import Rule30.ForwardLoomPhaseEndpoint

/-! A separate one-cell edit at the strobe reverses the answer
on equality. The same edit on unequal arms cannot change even
the relative time of the first report. -/
namespace Rule30.ForwardLoom.Duel
open Rotor.Front.Pair.Compass.Queue.Flare

theorem flipReading (j k : Nat) (x : Row) :
    Copy.flip (reading j k x) (pin j)=reading j k (Copy.flip x (pin j)) := by
  funext i
  rw [Copy.flip]
  split
  · rename_i h
    rw [h,crossing _ _ _ _ (Int.le_refl _),crossing _ _ _ _ (Int.le_refl _),
      Copy.flip,if_pos rfl]
  rename_i h
  rcases Int.lt_or_gt_of_ne h with l|l
  · exact commonReading _ _ _ _ _ l
  rw [crossing _ _ _ _ (by omega),crossing _ _ _ _ (by omega),Copy.flip,if_neg h]

theorem changedResult {p : CTS.Program} (s : Layout p) (e : Nat) (h : Enough s.east s.ticks) :
    Outcome (Copy.flip (run (s.start e) s.ticks) s.tap) (15+finish s.east s.west)
      (Accept s.east s.west (run (s.start e) s.ticks s.tap)) := by
  dsimp only [Layout.start,line,panel,Layout.tap,Layout.ticks] at *
  rw [contactRow _ _ _ _ h,flipReading,crossing _ _ _ _ (Int.le_refl _)]
  have g (x : Row) : Outcome (reading s.east s.west (Copy.flip x (pin s.east)))
      (15+finish s.east s.west) (Accept s.east s.west (x (pin s.east))) := by
    have a := response s.east s.west (Copy.flip x (pin s.east))
    simpa only [Copy.flip,if_true,Bool.not_not] using a
  exact g _

end Rule30.ForwardLoom.Duel

namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Duel (Layout Outcome Accept changedResult)
open Duel (sense)

variable (m n : Nat) (b : Bool)

theorem edited : Outcome (changed m n b) (lag m n) (m≠n ∨ b=false) := by
  have h : Accept (plan m n).east (plan m n).west (opening m n b (plan m n).tap) ↔
      m≠n ∨ b=false := by
    rw [←Bool.not_not (opening m n b (plan m n).tap),test]
    by_cases e : m=n
    · subst n
      rw [show (!(opening m m b (plan m m).tap))=sense (Duel.size m m) ↔
        opening m m b (plan m m).tap≠sense (Duel.size m m) by
          exact (by decide : ∀ x y : Bool, (!x)=y ↔ x≠y) _ _,ne_eq,ne_eq,bit]
      cases b <;> simp
    exact iff_of_true (.inl e) (.inl e)
  rw [←h,changed,opening,installed]
  exact changedResult (plan m n) _ (enough m n)

theorem intervention :
    first (start m m true) (signal m m) ∧ ¬Rotor.Front.Pair.Compass.Queue.Flare.rings (changed m m true) ∧
      ¬Rotor.Front.Pair.Compass.Queue.Flare.rings (start m m false) ∧ first (changed m m false) (lag m m) :=
  ⟨(result m m true).1 (.inr rfl),(edited m m true).2 (by simp),
    (result m m false).2 (by simp),(edited m m false).1 (.inr rfl)⟩

theorem unequal (e : m≠n) :
    first (start m n b) (signal m n) ∧ first (changed m n b) (lag m n) :=
  ⟨(result m n b).1 (.inl e),(edited m n b).1 (.inl e)⟩

end Rule30.SparseTag.Tuned
