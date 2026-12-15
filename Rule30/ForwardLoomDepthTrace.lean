import Rule30.ForwardLoomDepthReturn

/-! Same raw Queue, positive-duration simulation and independent
static word detector for every pair of operands. -/
namespace Rule30.SparseTag.Depth
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (silent)
open ForwardLoom.Scale (detector)
open Focus.Path (state)

variable (m n : Nat) (b : Bool)

theorem perpetual (i : Nat) : ¬CTS.halted (state program (raw m m false) i) := by
  by_cases l : i<size m m
  · exact (path m false).live i (by have := (lower m).1;unfold index;omega)
  rw [state,show i=size m m+(i-size m m) by omega,Focus.Path.plus]
  change ¬CTS.halted (At (At (CTS.initial program (raw m m false)) (size m m)) _)
  rw [(initial m false).1,stage,low,
    show closed (body m m)=book [body m m] by simp [book]]
  exact History.rewrites _ (by rw [position];omega) _

theorem steady (i : Nat) (a : Couple.Path target (raw m n b) i) :
    ¬CTS.halted (state program (raw m n b) i) := by
  by_cases h : m≠n ∨ b=true
  · obtain ⟨j,e⟩ := (source ..).mpr h
    intro f
    by_cases l : j<i
    · exact (a _ l).2 e
    rw [show j=i+(j-i) by omega,Focus.Path.plus] at e
    exact silent (p:=target) f _ e
  have g : m=n := Classical.byContradiction fun z => h (.inl z)
  have r : b=false := Bool.eq_false_iff.mpr (fun z => h (.inr z))
  rw [r,g]
  exact perpetual _ _

theorem trace : Record.Trace (raw m n b) (clock m n b) := by
  have h := detects m n b
  rw [encoded] at h
  refine ⟨loaded ..,rfl,rfl,steady _ _ _,?_,h⟩
  intro t l
  rw [length] at l
  apply (contact m n b).2.2.2
  have g : Duel.budget (size m n)≤(station m n).reserve := Nat.le_max_left _ _
  omega

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw m n b)) (code.row (raw m n b)) := by
  rw [encoded,←(contact m n b).1]
  exact (trace m n b).initial

theorem onTime :
    Record.stamp (raw m m true) (index m)=ticks (size m m) := by
  rw [(trace m m true).time,←ageEq,timed m true]

end Rule30.SparseTag.Depth
