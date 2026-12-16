import Rule30.CopperDartEncode

/-! The simulation follows every real command up to and including the first
empty tape. Its stationary detector is the pair 01 at the origin. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Flag (program detected)
open Fuse (input stage count pass extraSteps stop epoch strobe current record payload)
set_option maxRecDepth 4096
open Watched (alarm)

def Rel (sync : Bool) (s : CTS.Config program) (x : Row) :=
  ∃n a b i, live program (input n a b) i ∧ s=current n a b i ∧
    x=run (seed sync n a b) (time sync n a b i)

variable (sync : Bool) (n : Nat) (a b : Bool)

theorem firing (h : active a b) :
    alarm.fires (run (seed sync n a b) (date sync n a b)) ∧
    ∀ t<date sync n a b, ¬alarm.fires (run (seed sync n a b) t) := by
  simp only [atZero]
  exact ((layout sync n b).reported a b h).1

theorem quietForever (t : Nat) : ¬alarm.fires (run (seed sync n true true) t) := by
  rw [atZero];exact (layout sync n true).silent.1 t

def simulation : Simulation (@CTS.next program) CTS.halted alarm where
  Rel := Rel sync
  finish := by
    rintro _ _ ⟨n,a,b,i,h,rfl,rfl⟩ m
    have p := (Fuse.outcome n a b).1.mp ⟨i,m⟩
    have u := timely sync n a b i h p
    refine ⟨date sync n a b-time sync n a b i,?_⟩
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
    exact (firing sync n a b p).1
  advance := by
    rintro _ _ ⟨n,a,b,i,h,rfl,rfl⟩ m
    have y : live program (input n a b) (i+1) := by
      intro j l
      rcases Nat.eq_or_lt_of_le (show j≤i by omega) with rfl|g
      · exact m
      exact h _ g
    have u := rising sync n a b i (i+1) (by omega) y
    refine ⟨time sync n a b (i+1)-time sync n a b i,by omega,⟨n,a,b,i+1,y,?_,?_⟩,?_⟩
    · rw [Fuse.current,successor]
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
    intro j l z
    rw [←run_add] at z
    by_cases p : active a b
    · have g := timely sync n a b (i+1) y p
      exact (firing sync n a b p).2 _ (by omega) z
    obtain ⟨rfl,rfl⟩ := negative p
    exact quietForever sync n _ z

theorem begins :
    (simulation sync).Rel (CTS.initial program (input n a b)) ((encoding sync).row (input n a b)) :=
  ⟨n,a,b,0,by intro i l;omega,rfl,by rw [timeZero,installed];rfl⟩

end Rule30.Copper.Dart
