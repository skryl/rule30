import Rule30.QueueVetoUniformRead

/-! The observer runs from initialization. For a fresh label the first
simulation step includes the time spent reaching its source tape.
Every later physical row is exactly on the original simulation. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b : Bool)

def Rel (s : CTS.Config program) (x : Row) :=
  (Frontier.simulation fixed).Rel s x ∨
    ∃ w b, s=first (data w b) ∧ x=boot w b

theorem initial : (Frontier.simulation fixed).Rel (first (data w b)) (run (boot w b) (slot w b)) := by
  have h := begins fixed w b
  rw [encoded,List.tail_cons,List.headD_cons] at h
  rwa [matched]

def simulation : Simulation (@CTS.next program) CTS.halted Watched.alarm where
  Rel := Rel
  finish := by
    intro s x h l
    rcases h with z|⟨w,b,rfl,rfl⟩
    · exact (Frontier.simulation fixed).finish z l
    obtain ⟨j,p⟩ := (Frontier.simulation fixed).finish (initial w b) l
    exact ⟨slot w b+j,by rw [run_add];exact p⟩
  advance := by
    intro s x h l
    rcases h with z|⟨w,b,rfl,rfl⟩
    · obtain ⟨j,p,q,g⟩ := (Frontier.simulation fixed).advance z l
      exact ⟨j,p,Or.inl q,g⟩
    obtain ⟨j,p,q,g⟩ := (Frontier.simulation fixed).advance (initial w b) l
    refine ⟨slot w b+j,by omega,Or.inl ?_,?_⟩
    · rw [run_add];exact q
    intro k u
    by_cases f : k<slot w b
    · exact prior w b k (by rw [(schedule w b).2.1];omega)
    rw [show k=slot w b+(k-slot w b) by omega,run_add]
    exact g _ (by omega)

theorem rings (a : bit w b=false) :
    Watched.Control.First (boot w b) (reportAt w.length) := by
  have z := Frontier.rings fixed w b a
  constructor
  · rw [(schedule w b).2.2.1,observe]
    exact z.1
  intro i l
  by_cases f : i<slot w b
  · exact prior w b i (by rw [(schedule w b).2.1];omega)
  rw [show i=slot w b+(i-slot w b) by omega,observe]
  exact z.2 _ (by rw [(schedule w b).2.2.1] at l;omega)

theorem quiet (a : bit w b=true) (t : Nat) : ¬Watched.alarm.fires (run (boot w b) t) := by
  by_cases f : t<slot w b
  · exact prior w b t (by rw [(schedule w b).2.1];omega)
  rw [show t=slot w b+(t-slot w b) by omega,observe]
  exact Frontier.quiet fixed w b a _

theorem heartbeat : Failed (run (boot w b)) 0 ↔ bit w b=false := by
  have a := plate w b
  have q : run (line w b) (arrival w.length) (hubAt w.length+31)=bit w b := by
    have h := congrFun (contact w b) (origin w.length)
    rw [boot,Copper.translate,show shift w.length+origin w.length=hubAt w.length+31 by
      unfold shift origin;omega,value] at h
    exact h
  rw [boot,Copper.centered,shift,Copper.inTime a (Copper.clean a.1 (enough w.length)),q]

theorem decision (u : Word) :
    let x := encode.row u
    let s := first (data u.tail (u.headD false))
    (Halts CTS.next CTS.halted s ↔ Watched.alarm.eventually x) ∧
    (Failed (run x) 0 ↔ Watched.alarm.eventually x) ∧
    (Watched.alarm.eventually x ↔ total u%2=0) := by
  have h : bit u.tail (u.headD false)=odd (total u) := by
    cases u
    · rfl
    exact Parity.xor _ _
  have g : Halts CTS.next CTS.halted (first (data u.tail (u.headD false))) ↔
      Watched.alarm.eventually (boot u.tail (u.headD false)) :=
    simulation.correct (Or.inr ⟨_,_,rfl,rfl⟩)
  dsimp only
  rw [installed]
  have s := (halting u.tail (u.headD false)).symm.trans g
  refine ⟨g,(heartbeat ..).trans s,s.symm.trans ?_⟩
  rw [h,odd,decide_eq_false_iff_not]
  omega

end Rule30.QueueVeto.Frontier.Uniform
