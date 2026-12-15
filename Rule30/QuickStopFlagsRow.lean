import Rule30.QuickStopFlagsCode

/-! Each command has a positive comparison interval. One fixed
simulation covers the initial scan, all copying generations, the
tested generation and the growing queue after the reports. -/
namespace Rule30.Quick.Stop.Flags
open Rotor.Front.Pair.Compass.Queue.Flare
open Grove (target program input home base stepAt)

def view (d : Nat) (w : Tape) (j : Nat) := run (start d w) (clock j)

def sim : Simulation (@CTS.next program) target.marked alarm where
  Rel s x := ∃ d w j,w.length=2^d ∧ s=source d w j ∧ x=view d w j
  finish := by
    rintro _ _ ⟨d,w,j,e,rfl,rfl⟩ f
    obtain ⟨t,l,_,a⟩ := (between e j).mpr f
    exact ⟨t-clock j,by rw [view,←run_add,Nat.add_sub_of_le l];exact a⟩
  advance := by
    rintro _ _ ⟨d,w,j,e,rfl,rfl⟩ f
    have y := forward j (j+1) (by omega)
    refine ⟨clock (j+1)-clock j,by omega,⟨d,w,j+1,e,(Focus.Path.successor ..).symm,?_⟩,?_⟩
    · rw [view,view,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l h
    rw [view,←run_add] at h
    exact f ((between e j).mp ⟨_,by omega,by omega,h⟩)

variable {d : Nat} {w : Tape}

theorem initial (h : w.length=2^d) :
    sim.Rel (home (input d w)) (code.row (input d w)) :=
  ⟨d,w,0,h,rfl,encoded h⟩

theorem certificate (h : w.length=2^d) :
    alarm.eventually (code.row (input d w)) ↔ Halts CTS.next target.marked (home (input d w)) :=
  (sim.correct (initial h)).symm

theorem functional {s q : Grove.Entry} {x : Row} (a : sim.Rel s x) (b : sim.Rel q x) : s=q := by
  obtain ⟨d,w,j,e,rfl,u⟩ := a
  obtain ⟨f,v,i,g,rfl,r⟩ := b
  have y := u.symm.trans r
  unfold view start at y
  have k : d=f := (Plan.distinct y).1
  subst f
  obtain ⟨p,z⟩ := Plan.identity y (by simp [build,e,g])
  have c : w=v := by
    have h := congrArg Plan.bits p
    exact List.append_cancel_left h
  have t : j=i := by
    rcases Nat.lt_trichotomy j i with t|t|t
    · have := forward j i t;omega
    · exact t
    have := forward i j t;omega
  rw [c,t]

theorem breaks (h : w.length=2^d) :
    (¬recovers (code.row (input d w)) ↔ Halts CTS.next target.marked (home (input d w))) ∧
    (¬cyclic (code.row (input d w)) ↔ Halts CTS.next target.marked (home (input d w))) ∧
    ((∃ t,mark (code.row (input d w)) t) ↔ Halts CTS.next target.marked (home (input d w))) := by
  rw [←certificate h,encoded h]
  exact (active d w).exact_stop (spaced _)

theorem trial_input (h : w.length=2^d) (k : Nat) :
    run (start d w) (22*k+14) 0=true ↔ target.marked (source d w (stepAt k)) := by
  rw [show 22*k+14=11*(2*k+1)+3 by omega,(active d w).operand,command h,stepAt,
    show (6*k+5)/6=k by omega]
  exact (and_iff_right (by omega)).symm

theorem earlier (h : w.length=2^d) (k : Nat) :
    memory (line d w) (2*k+1)=true ↔
      ∃ j,j<k ∧ target.marked (source d w (stepAt j)) := by
  rw [stored]
  constructor
  · rintro ⟨n,e,f⟩
    obtain ⟨i,m,rfl⟩ := (selected _ _ _).mp f
    exact ⟨base d+i,by unfold trial at e;omega,(classified h _).mpr ⟨i,m,rfl⟩⟩
  rintro ⟨j,l,g⟩
  obtain ⟨_,y⟩ := (command h _).mp g
  rw [stepAt,show (6*j+5)/6=j by omega] at y
  exact ⟨_,by omega,y⟩

theorem test (d : Nat) (w : Tape) (k : Nat) :
    run (start d w) (22*k+17) 3=
      (memory (line d w) (2*k+1) == run (start d w) (22*k+14) 0) := by
  rw [show 22*k+14=11*(2*k+1)+3 by omega,show 22*k+17=11*(2*k+1)+6 by omega,
    (active d w).operand,(active d w).decision]

end Rule30.Quick.Stop.Flags
