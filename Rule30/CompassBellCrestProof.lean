import Rule30.CompassBellCrestBlock

/-!
The accepted run stops at the alarm. If every instruction has
a nonempty successor and the endpoint is never reached, the
receiver is silent at every tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

variable {B : Nat} {d w : Word} (s : Ready B d w) (p : Target) (j : Nat)
include s

theorem Ready.push (ne : steps p w j≠[]) (non : ¬last p w j)
    (pending : steps p w (j+1)≠[]) (ok : Safe B d p w j) :
    Safe B d p w (j+1) := by
  have a := s.balanceAt p j ne non ok.1 pending
    (s.spacing p j) (Nat.le_refl _)
  rw [s.bandAt p (j+1) pending] at a
  refine ⟨by omega,?_⟩
  intro t lt h
  by_cases l : t<tick B p w j
  · exact ok.2 t l h
  by_cases b : t≤sent B d p w j
  · exact (s.waiting p j ne non (by omega) b).2 h.2
  have v := s.balanceAt p j ne non ok.1 pending (by omega : sent B d p w j<t)
    (Nat.le_of_lt lt)
  have u := s.rankLimit p j pending (by omega : sent B d p w j<t+1) lt
  have g := (s.step t).resolve_right (fun e => e.1 h.2)
  have z := h.1
  omega

theorem Ready.prefixSafe (a : ∀ i≤j, steps p w i≠[]) (b : ∀ i<j, ¬last p w i) :
    Safe B d p w j := by
  induction j with
  | zero => exact s.init p
  | succ j ih =>
    refine s.push p j (a j (by omega)) (b j (by omega)) (a _ (by omega)) ?_
    exact ih (fun i x => a i (by omega)) (fun i x => b i (by omega))

theorem Ready.silent (a : ∀ i, steps p w i≠[]) (b : ∀ i, ¬last p w i) :
    ∀ t, ¬alarm B d p w t := by
  intro t
  exact (s.prefixSafe p (t+1) (fun i _ => a i) (fun i _ => b i)).2 t (s.enoughTime p (t+1))

theorem Ready.pulse (a : ∀ i≤j, steps p w i≠[]) (b : ∀ i<j, ¬last p w i)
    (c : last p w j) :
    alarm B d p w (tick B p w j) ∧ ∀ t<tick B p w j, ¬alarm B d p w t := by
  have o := s.prefixSafe p j a b
  exact ⟨⟨o.1,(s.atOpen p j (a j (Nat.le_refl _))).mpr c⟩,o.2⟩

theorem Ready.arrival (a : ∀ i≤j, steps p w i≠[]) (b : ∀ i<j, ¬last p w i)
    (c : last p w j) :
    let f := place B d w
    let t := tick B p w j
    run (board B d w) (time f t) (site d f t)=true ∧
      (∀ k, time f k<time f t → ¬alarm B d p w k) := by
  dsimp only
  have u := s.pulse p j a b c
  refine ⟨u.1.2.2,?_⟩
  intro k lt
  apply u.2 k
  by_cases e : k<tick B p w j
  · exact e
  have m : ∀ r, tick B p w j≤r →
      time (place B d w) (tick B p w j)≤time (place B d w) r := by
    intro r le
    induction r with
    | zero => rw [show tick B p w j=0 by omega]; exact Nat.le_refl _
    | succ r ih =>
      by_cases p0 : tick B p w j=r+1
      · rw [p0]; exact Nat.le_refl _
      have l := ih (by omega)
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt l ((activeTrace s.fits).walk r).1)
  exact False.elim (Nat.not_le_of_gt lt (m k (by omega)))

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
