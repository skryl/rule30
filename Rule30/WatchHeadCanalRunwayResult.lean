import Rule30.WatchHeadCanalRunwayRecovery
import Rule30.WatchHeadCanalRunwayEarly
import Rule30.WatchHeadCanalRunwayLate

/-! One rule, one common western field, one detector at sites
0 and 1. The four positives have ordered distinct report times,
and each actual marked-head edit blocks all reports. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Compass.Pulse (Word)
open Dock.Seed (prog goal source)

def Positive (n : Nat) (w : Word) (k m t s : Nat) (p : Bool) : Prop :=
  let c := sender n w
  Age.Run prog c 0 k m ∧
    goal.marked (iterateSource CTS.next (source w) k) ∧
    (∀ i<k, ¬goal.marked (iterateSource CTS.next (source w) i)) ∧
    c.RawReport (Fast.shape prog) 1 k 0 ∧ Tested c (3*k) m t p ∧
    Watched.Control.First c.x s

variable (n : Nat)

private theorem witness {w : Word} {k m t s : Nat} {p : Bool}
    (g : Age.Run prog (sender n w) 0 k m)
    (l : ∀ i<k, ¬goal.marked (iterateSource CTS.next (source w) i))
    (u : Tested (sender n w) (3*k) m t p)
    (h : Watched.Control.First (place n w) s) : Positive n w k m t s p := by
  let c := sender n w
  have e := g.endState (c.start (p:=prog) (w:=w) rfl)
  have b := (c.mark (p:=goal) e).mpr u.2.1
  exact ⟨g,b,l,(reports n w k).mp b,u,h⟩

private theorem prior (w : Word) (i : Nat) (l : i<1) :
    ¬goal.marked (iterateSource CTS.next (source w) i) := by
  rw [show i=0 by omega]
  exact fun h => (by decide : (0:Nat)≠1) (congrArg Fin.val h.1)

theorem four :
    Positive n [false,true] 1 3 6 (4312345+129*n) true ∧
    Positive n [true] 1 49 98 (4312358+129*n) true ∧
    Positive n [true,true] 1 385 770 (4312410+129*n) false ∧
    Positive n [true,false] 3 3545 7090 (4312592+129*n) false :=
  ⟨witness n (firstState n false true).1 (prior _) (directMark n false) (early n),
    witness n (single n).2.2.1 (prior _) (singletonMark n) (one n),
    witness n (firstState n true true).1 (prior _) (directMark n true) (both n),
    witness n (route n false).1 Dock.Seed.generation.2.2.2.2.2.2.1
      (generatedMark n false) (late n)⟩

theorem repeated :
    let c := sender n [true,true]
    c.RawReport (Fast.shape prog) 1 1 0 ∧
    c.RawReport (Fast.shape prog) 1 3 0 ∧
    Tested c 3 385 770 false ∧ Tested c 9 3529 7058 true ∧
    Recovered c 4 770 6288 true (4312345+129*n) :=
  ⟨(four n).2.2.1.2.2.2.1,
    (reports n [true,true] 3).mp (by unfold Plan.Target.marked;decide +kernel),
    directMark n true,generatedMark n true,bothMarks n⟩

private theorem yes {w : Word} {k m t s : Nat} {p : Bool} (h : Positive n w k m t s p) :
    Dock.Seed.marked w ∧ Watched.alarm.eventually (place n w) :=
  ⟨⟨k,h.2.1⟩,⟨s,h.2.2.2.2.2.1⟩⟩

theorem classify (w : Word) (l : w.length≤2) :
    (Dock.Seed.marked w ∧ Watched.alarm.eventually (place n w)) ∨
    (¬Dock.Seed.marked w ∧ ¬Watched.alarm.eventually (place n w)) := by
  match w with
  | [] => exact .inr ⟨absent _ (by decide),vacant n⟩
  | [false] => exact .inr ⟨absent _ (by decide),zero n⟩
  | [true] => exact .inl (yes n (four n).2.1)
  | [false,false] => exact .inr ⟨absent _ (by decide),zeroZero n⟩
  | [false,true] => exact .inl (yes n (four n).1)
  | [true,false] => exact .inl (yes n (four n).2.2.2)
  | [true,true] => exact .inl (yes n (four n).2.2.1)
  | _::_::_::_ => simp at l

theorem works (w : Word) (l : w.length≤2) :
    let x := (encode n).row w
    let c := sender n w
    x=c.x ∧ c.Loaded prog ∧
    (Watched.alarm.eventually x ↔ Halts CTS.next goal.marked (source w)) ∧
    (Watched.alarm.eventually x ↔ ∃ k, c.RawReport (Fast.shape prog) 1 k 0) := by
  have h : Watched.alarm.eventually ((encode n).row w) ↔ Dock.Seed.marked w := by
    rw [built]
    rcases classify n w l with ⟨e,q⟩|⟨e,q⟩
    · exact iff_of_true q e
    exact iff_of_false q e
  exact ⟨built n w,loaded n w,h,h.trans (observed n w)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
