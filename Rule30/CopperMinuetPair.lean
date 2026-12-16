import Rule30.CopperMinuetCross

/-! Across the entire execution, bit pairs on the forty-command grid report exactly a singleton return on that same command. The equivalence uses no readiness test, shape test or length oracle. -/
namespace Rule30.Copper.Minuet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Latch (machine Emitter initial seed)
open Weave (start)

def Holds (P : Word) (s : Weave.State) (j : Nat) :=
  High (start (machine P).compile s) j ∧ High (start (machine P).compile s) (j+20)

theorem exact_pair {P : Word} {s : Weave.State} {j : Nat}
    (live : s.2≠[]) (a : j%4=0) (h : Holds P s j) :
    ∃p,iterateSource CTS.next (start (machine P).compile s) j=
      start (machine P).compile (p,[false]) := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    by_cases d : j<fee P s
    · obtain ⟨r,w⟩ := crossing d a h.1 h.2
      rcases s with ⟨p,u⟩
      change u=[false] at w
      subst u j
      exact ⟨p,rfl⟩
    let y := (machine P).turn s
    have z : y.2≠[] := List.length_pos_iff.mp (Track.Latch.thick P s live 1)
    have f : iterateSource CTS.next (start (machine P).compile s) (fee P s)=
        start (machine P).compile y :=
      (Weave.step _ _).trans (congrArg (start (machine P).compile) ((machine P).exactly s))
    have g : j=fee P s+(j-fee P s) := by omega
    have p := List.length_pos_iff.mpr live
    have q := price P s
    rw [Nat.mul_assoc 8] at q
    have b : Holds P y (j-fee P s) := by
      rw [Holds,High,High,g,Nat.add_assoc,Code.plus,Code.plus,f] at h
      exact h
    rw [g,Code.plus,f]
    exact ih (j-fee P s) (by omega) z (by omega) b

variable {P v : Word} {H : Prop} {j : Nat}

theorem zero_pair (g : Emitter P v H) (a : j%8=0) :
    High (initial P v) j ∧ High (initial P v) (j+20) ↔
    iterateSource CTS.next (initial P v) j=seed P := by
  constructor
  · intro h
    have l : v≠[] := fun eq => g.ongoing 0 ((Weave.empty v).mpr eq)
    obtain ⟨p,b⟩ := exact_pair (P:=P) (s:=(false,v)) (j:=j) l (by omega) h
    cases p
    · exact b
    have y := (Track.Latch.Clock.phase g j).trans a
    change (iterateSource CTS.next (start (machine P).compile (false,v)) j).phase.val=0 at y
    rw [b] at y
    contradiction
  intro h
  have u := Track.Latch.sample P h
  exact ⟨u.1,u.2.2⟩

theorem pair (g : Emitter P v H) (k : Nat) :
    High (initial P v) (40*k) ∧ High (initial P v) (40*k+20) ↔ Return P v k :=
  zero_pair g (by omega)

theorem reports (g : Emitter P v H) (retry : Nat → Nat) (k : Nat) :
    Track.Latch.read P v retry (40*k)=true ∧ Track.Latch.read P v retry (40*k+20)=true ↔
      Return P v k := by
  rw [Track.Latch.physical,Track.Latch.physical,pair g]

end Rule30.Copper.Minuet
