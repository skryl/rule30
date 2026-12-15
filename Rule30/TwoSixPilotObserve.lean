import Rule30.TwoSixPilotBoot

/-!
Compose a finite-history checker with the invariant pilot. The
argument applies to any sound checker which accepts each genuine
halting history. Only the current support, as a finite word, is
provided to the final Boolean observer.
-/
namespace Rule30.Two.Six.Pilot
open Ray (Table)
open Ray.Field (Board)
open Log (Entry raw payload history)

abbrev Judge := {m : Nat} → Table m → Entry m → List Nat → Bool

structure Correct (test : Judge) : Prop where
  sound : ∀ {m} (p : Table m) a w, test p a w=true →
    Halts (Finite.step p) (Finite.stopped p) a
  complete : ∀ {m} (p : Table m) a n, Log.valid a →
    Finite.stopped p (iterateSource (Finite.step p) a n) → test p a (history p a n)=true

def inspect (test : Judge) (s : Board) :=
  let m := arity s
  let p := Ray.ROM.decode (read s) m
  test p (original s m) (payload s (Ray.ROM.length m))

def observe (test : Judge) (v : List Bool) := inspect test (Log.unpack v)

variable {m : Nat} (p : Table m) (c : Ray.State m) {test : Judge}

theorem read_at (t : Nat) :
    inspect test ((board p c).after t)=test p (Finite.initial c)
      (payload ((board p c).after t) (Ray.ROM.length m)) := by
  rw [inspect,number]
  simp only [program,source]

theorem Correct.sound_at (h : Correct test) (t : Nat) {v : List Bool}
    (g : Log.support (run (encoder.row (Log.input p c)) t) v) (a : observe test v=true) :
    Halts (Two.step p) (Two.stopped p) c := by
  rw [Log.unique_support g (ends p c t),observe,
    Log.unpack_strip ((calibrated_board p c).after _),read_at] at a
  exact (Finite.equivalent p c).mpr (h.sound p _ _ a)

theorem Correct.complete_at (h : Correct test) (n : Nat)
    (a : Finite.stopped p (iterateSource (Finite.step p) (Finite.initial c) n)) :
    observe test (Log.strip ((board p c).after (date p c n)))=true := by
  rw [observe,Log.unpack_strip ((calibrated_board p c).after _),read_at,written]
  exact h.complete p _ n (Log.valid.initial c) a

theorem Correct.single_row (h : Correct test) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t v, Log.support (run (encoder.row (Log.input p c)) t) v ∧ observe test v=true := by
  constructor
  · intro a
    obtain ⟨n,k⟩ := (Finite.equivalent p c).mp a
    exact ⟨_,_,ends p c (date p c n),h.complete_at p c n k⟩
  rintro ⟨t,v,g,a⟩
  exact h.sound_at p c t g a

def fullAudit : Judge := fun p a w =>
  match Log.audit p w w.length with
  | none => false
  | some (b,z) => decide (a=b) && decide (p z.1=Instr.halt)

theorem correct : Correct fullAudit := by
  constructor
  · intro m p a w h
    rw [fullAudit] at h
    split at h
    · contradiction
    next b z e =>
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      obtain ⟨rfl,f⟩ := h
      obtain ⟨n,_,rfl,_⟩ := (Log.audit_sound e).2.sound
      exact ⟨n,f⟩
  intro m p a n h f
  have b := (Log.certified p a n).audit h (Nat.le_refl _)
  simp only [fullAudit,b,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨trivial,f⟩

theorem single_row :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t v, Log.support (run (encoder.row (Log.input p c)) t) v ∧ observe fullAudit v=true :=
  correct.single_row p c

end Rule30.Two.Six.Pilot
