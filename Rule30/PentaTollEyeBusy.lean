import Rule30.PentaTriadSource

/-! The two-counter compiler never has an empty generation.
Consequently positive progress in slot time follows from matching
prefixes of the two physical streams, even without any bound or
ordering hypothesis on their dates. -/
namespace Rule30.Penta.Toll.Eye
open Triad (Word read beginAt Pass)
set_option Elab.async false
variable {Q : Type} {p : Counter.Program Q} {q r : Bool} {w u : Word Q}

def generation (p : Counter.Program Q) (q : Bool) (w : Word Q) : Nat → Word Q
  | 0 => w
  | k+1 => generation p (Triad.read p q w).last (Triad.read p q w).out k

def Busy (p : Counter.Program Q) (q : Bool) (w : Word Q) := ∀k,generation p q w k≠[]

theorem Busy.current (h : Busy p q w) : w≠[] := h 0

theorem Busy.next (h : Busy p q w) : Busy p (Triad.read p q w).last (Triad.read p q w).out :=
  fun k => h (k+1)

theorem nonemptyBefore (h : Pass p q w r u) (a : u≠[]) : w≠[] := by
  intro e
  rw [Pass,e,Triad.read] at h
  exact a (congrArg Triad.Result.out h).symm

theorem further (h : Pass p q w r u) (k : Nat) :
    generation p q w (k+1)=generation p r u k := by
  unfold Pass at h
  rw [generation,h]

theorem begins (s : Two.Config Q) : beginAt s≠[] := by
  have h := Counter.input_ne s
  simp [beginAt,Triad.encoded,h]

theorem occupied (p : Counter.Program Q) (s : Two.Config Q) : Busy p false (beginAt s) := by
  intro k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    cases k with
    | zero => exact begins _
    | succ k =>
      by_cases e : Two.stopped p s
      · rw [generation,Triad.forever e]
        exact ih _ (by omega) _
      rcases Triad.instruction e with a|⟨_,_,_,_,a,b,c,d⟩
      · rw [further a]
        exact ih _ (by omega) _
      rw [further a]
      match k with
      | 0 => exact nonemptyBefore b (nonemptyBefore c (nonemptyBefore d (begins _)))
      | 1 => rw [further b];exact nonemptyBefore c (nonemptyBefore d (begins _))
      | 2 => rw [further b,further c];exact nonemptyBefore d (begins _)
      | k+3 =>
        rw [further b,further c,further d]
        exact ih _ (by omega) _

end Rule30.Penta.Toll.Eye
