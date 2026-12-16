import Rule30.DoubleTapePentRadixShiftTag

/-! A common exterior and detector for four starts and all times.
The appendants are read cyclically and the selected location for
each new literal comes only from the two live commands. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Ivy.Fifo (line)
open Hub (first)

variable {p : Schedule} {d : Nat} {x : Row}

def Related (a : p.Repeats d) (c : CTS.Config (p.source d a.1)) (x : Row) :=
  ∃z i k,Installed z p i ∧ c=Ivy.Fifo.config (p.source d a.1) (start i) k ∧ x=orbit z k

def simulation (a : p.Repeats d) :
    Simulation (@CTS.next (p.source d a.1)) (@CTS.halted (p.source d a.1)) detector where
  Rel := Related a
  finish := by
    rintro _ _ ⟨z,i,k,g,rfl,rfl⟩ h
    refine ⟨965,?_⟩
    rw [orbit,←run_add]
    exact (g.alarm a _).2.mpr ⟨k,rfl,h⟩
  advance := by
    rintro _ _ ⟨z,i,k,g,rfl,rfl⟩ h
    refine ⟨period,by decide,⟨z,i,k+1,g,(Ivy.Fifo.config.succ _ _ _).symm,?_⟩,?_⟩
    · rw [orbit,orbit,Nat.mul_succ,run_add]
    intro j l b
    rw [orbit,←run_add,(g.alarm a _).2] at b
    obtain ⟨r,e,q⟩ := b
    have u : k=r := by unfold anchor period at *;omega
    exact h (u.symm ▸ q : line (p.source d a.1) (start i) k=[])

theorem domain (a : p.Repeats d) :
    ∃e : Encoding,∀i,(simulation a).Rel (CTS.initial _ (start i)) (e.row (start i)) ∧
      (Halts CTS.next CTS.halted (CTS.initial (p.source d a.1) (start i)) ↔
        detector.eventually (e.row (start i))) := by
  obtain ⟨e,g⟩ := installation a
  refine ⟨e,fun i => ?_⟩
  have h : (simulation a).Rel (CTS.initial _ (start i)) (e.row (start i)) :=
    ⟨e.row (start i),i,0,g i,rfl,rfl⟩
  exact ⟨h,(simulation a).correct h⟩

theorem Installed.branch {i : Data} (s : Installed x p i) (m : Nat) (e : Bool) :
    let j := (p.current i m).2
    let d := p.data m
    Carry (run (changed (orbit x (2*m)) e) 9295) p m
      (left e j d.1) (middle e j d.1 d.2) (right e j d.2) := by
  have t := s.visit m
  unfold base at t
  exact Shift.carry (t.branch e).2.2.2.2.2

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
