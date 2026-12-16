import Rule30.CopperPrismCalendar
import Rule30.CompassBellCrestDrain

/-! The unique terminal singleton of Drain turns the recoded Siren stream into a pure train after any accepting run. There is no ordinary data left behind the first flag. -/
namespace Rule30.Copper.Quartz
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
abbrev target := Bell.Crest.Scan.compiled
abbrev seed := Drain.seed
abbrev Stream (j : Nat) := Prism.stream (target p) (seed p w) j
abbrev Mark (j : Nat) := Prism.Mark (target p) (seed p w) j
abbrev Yes := Prism.Yes p w

theorem high (c : CTS.Config (Drain.compile p)) :
    (target p).marked c ↔ (Drain.machine p).high c := by
  change (c.phase=(target p).mark ∧ _) ↔ (c.phase.val+1=(Drain.machine p).period ∧ _)
  refine and_congr_left' ?_
  rw [Fin.ext_iff]
  change c.phase.val=(Drain.machine p).period-1 ↔ _
  have := (Drain.machine p).period_pos
  omega

theorem exactTarget : Prism.Yes (target p) (seed p w) ↔ Yes p w := by
  unfold Yes Prism.Yes
  rw [Drain.pulse p w]
  exact exists_congr fun j => high p (Drain.trace p w j)

theorem first {n : Nat} (e : Drain.Final p w n) :
    Siren.First (target p) (Drain.initial p w) n := by
  constructor
  · apply (high p _).mpr
    change (Drain.machine p).high (Drain.Machine.path (Drain.initial p w) n)
    rw [e.final]
    exact (Drain.machine p).high_terminal
  intro i l g
  have a := (high p _).mp g
  exact (Nat.ne_of_lt ((e.earlier i l).2.2 a.2)) a.1

theorem seen {n : Nat} (e : Drain.Final p w n) (j : Nat) :
    none∈Stream p w j ↔ n<j := by
  rw [Stream,←Siren.occurs,←(Prism.tracks _ _ j).1,←Siren.test,Prism.original,
    Siren.exactFirst _ _ n (first p w e)]
  omega

theorem alone {n : Nat} (e : Drain.Final p w n) : Stream p w (n+1)=[none] := by
  obtain ⟨u,a,_,_,_,b⟩ := Siren.generated _ (seed p w) n (first p w e)
  have g : (Drain.trace p w n).tape=[true] := by
    change (Drain.Machine.path (Drain.initial p w) n).tape=_
    rw [e.final];rfl
  have d : true::u=[true] := (congrArg CTS.Config.tape a.symm).trans g
  have z : u=[] := (List.cons.inj d).2
  subst u
  have k := (Prism.tracks (target p) (seed p w) (n+1)).1
  rw [Prism.original,Nat.mul_succ,b] at k
  have v : 4=4*(Stream p w (n+1)).length :=
    (congrArg List.length k).trans (Siren.length _)
  have l : (Stream p w (n+1)).length=1 := by omega
  have h := (seen p w e (n+1)).mpr (Nat.lt_succ_self _)
  obtain ⟨x,y,m⟩ := List.append_of_mem h
  rw [m] at l
  simp only [List.length_append,List.length_cons] at l
  rw [m,List.length_eq_zero_iff.mp (show x.length=0 by omega),
    List.length_eq_zero_iff.mp (show y.length=0 by omega)];rfl

end Rule30.Copper.Quartz
