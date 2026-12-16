import Rule30.TrackPostMove

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)

inductive Report (u : Word) (P : CTS.Program) :
    Bool → Nat → Fin P.size → Prop where
  | here {a i} (z : End u a) : Report u P false a i
  | step {boot a i t} (f : Move u boot a (P.rules i) t)
      (r : Report u P false t (turn (P:=P) i)) : Report u P boot a i

variable {u v : Word} (h : u≠[]) {a j t : Nat} {boot : Bool}
variable {P : CTS.Program} {i : Fin P.size}

theorem noMove (r : End u a) (w : Word) : ¬Move u false a w t := by
  rintro ⟨_,_,_,m,_⟩
  obtain ⟨_,x⟩ : ∃e,Ready u a e _ _ := m
  exact x.live r

include h in
theorem verify (x : Report u P boot a i)
    (g : Init u j v boot) (e : a=launch j v) :
    Halts CTS.next CTS.halted (⟨i,v⟩ : CTS.Config P) := by
  induction x generalizing j v with
  | here z =>
    cases j with
    | zero => exact False.elim ((Nat.lt_irrefl 0) g)
    | succ j =>
      rw [e] at z
      exact ⟨0,(ended h j).mp z⟩
  | @step boot a i t f _ ih =>
    subst a
    cases v with
    | nil => exact ⟨0,rfl⟩
    | cons b v =>
      have y := (move h g _).mp f
      obtain ⟨n,r⟩ := ih (j:=j+3) (show 0<j+3 by omega) y
      refine ⟨n+1,?_⟩
      rw [iterateSource,advancePhase];exact r

include h in
theorem complete (g : Init u j v boot)
    (z : Halts CTS.next CTS.halted (⟨i,v⟩ : CTS.Config P)) :
    Report u P boot (launch j v) i := by
  obtain ⟨n,q⟩ := z
  induction n generalizing j i v boot with
  | zero =>
    change v=[] at q
    subst v
    unfold Init at g
    split at g <;> rename_i e
    · exact False.elim (h g.2.symm)
    rw [Bool.eq_false_iff.mpr e]
    cases j with
    | zero => omega
    | succ j => exact .here ((ended h j).mpr rfl)
  | succ n ih =>
    cases v with
    | nil =>
      unfold Init at g
      split at g <;> rename_i e
      · exact False.elim (h g.2.symm)
      rw [Bool.eq_false_iff.mpr e]
      cases j with
      | zero => omega
      | succ j => exact .here ((ended h j).mpr rfl)
    | cons b v =>
      rw [iterateSource,advancePhase] at q
      exact .step ((move h g _).mpr rfl)
        (ih (j:=j+3) (show 0<j+3 by omega) q)

end Rule30.TrackPost
