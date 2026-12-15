import Rule30.CompassBellCrestProof
import Rule30.CompassQueueHeader
import Rule30.DrainUnique

/-!
Compile any marked cyclic tag system. Drain ensures that the rear
is never left behind on a silent run. On every accepting run the
last live opening reaches the first pulse covering that rear.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

variable (p : Target) (w : Word)

def compiled : Target where
  prog := Drain.compile p
  mark := ⟨(Drain.compile p).size-1,by have := (Drain.compile p).positive;omega⟩
  width := (List.ofFn fun i => ((Drain.compile p).rules i).length).foldr Nat.max 0+2
  expands := by omega
  fits := by
    intro i
    apply Nat.le_trans _ (Nat.le_add_right _ 2)
    exact Queue.maxBound (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem rawTape (j : Nat) :
    (Drain.trace p w j).tape=steps (compiled p) (Drain.seed p w) j :=
  (Port.Signal.correspondence (compiled p) (Drain.seed p w) j).1

theorem nonempty : Drain.seed p w≠[] := by
  intro e
  have h := (Drain.exhaustion p w).mpr ⟨0,e⟩
  obtain ⟨n,u,f⟩ := Drain.terminal p w h
  exact (f.earlier 0 u).1 e

theorem finalSlot (j : Nat) (f : Drain.Final p w j) :
    last (compiled p) (Drain.seed p w) j := by
  have a : (Drain.trace p w j).tape=[true] := by
    change (Drain.Machine.path (Drain.initial p w) j).tape=_
    rw [f.final]
    rfl
  have e := (Port.Signal.correspondence (compiled p) (Drain.seed p w) j).2
    (by change (Drain.trace p w j).tape≠[];rw [a];simp)
  have r : (Drain.trace p w j).phase.val+1=(Drain.compile p).size := by
    change (Drain.Machine.path (Drain.initial p w) j).phase.val+1=_
    rw [f.final]
    exact (Drain.machine p).high_terminal.1
  rw [last,terminal,←rawTape,armed,decide_eq_true_eq,←e,Fin.ext_iff]
  change (Drain.trace p w j).phase.val=(Drain.compile p).size-1 ∧ _
  exact ⟨by omega,a⟩

variable {B : Nat} {d : Word} (s : Ready B d (Drain.seed p w))
include s

theorem accepting (h : Halts CTS.next p.marked (CTS.initial p.prog w)) :
    let q := compiled p
    let u := Drain.seed p w
    ∃ j, Drain.Final p w j ∧ alarm B d q u (tick B q u j) ∧
      ∀ t<tick B q u j, ¬alarm B d q u t := by
  obtain ⟨j,_,f⟩ := Drain.terminal p w h
  refine ⟨j,f,s.pulse _ _ ?_ ?_ (finalSlot p w j f)⟩
  · intro i le
    rcases Nat.lt_or_eq_of_le le with l|rfl
    · rw [←rawTape]
      exact (f.earlier i l).1
    rw [(finalSlot p w _ f).2]
    simp
  intro i l e
  exact (f.earlier i l).2.1 ((rawTape p w i).trans e.2)

theorem rejecting (h : ¬Halts CTS.next p.marked (CTS.initial p.prog w)) :
    ∀ t, ¬alarm B d (compiled p) (Drain.seed p w) t := by
  apply s.silent
  · intro j e
    exact h ((Drain.exhaustion p w).mpr ⟨j,(rawTape p w j).trans e⟩)
  intro j e
  exact h ((Drain.singleton p w).mpr ⟨j,(rawTape p w j).trans e.2⟩)

theorem equivalent :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ t, alarm B d (compiled p) (Drain.seed p w) t := by
  constructor
  · intro h
    obtain ⟨j,_,a,_⟩ := accepting p w s h
    exact ⟨_,a⟩
  rintro ⟨t,a⟩
  exact Classical.byContradiction fun h => rejecting p w s h t a

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
