import Rule30.DoubleRelayBobbinTrackStride

/-! Exact first halt times and a fixed arithmetic progression of three-command tests. Only the original record count and payload length set this schedule. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Stride
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones mass)
set_option Elab.async false
variable {P w : Word} {s : State} {j k n : Nat}

theorem last (h : 0<P.length) (e : ((machine P).state s k).2=[]) :
    Ends (Weave.start (machine P).compile s) (reserve s + 8*(P.length-1)*tally P s k) := by
  rw [←paid h e]
  intro t
  refine ⟨fun u => Nat.le_of_not_gt (fun b => Timing.before_clock P s k b u),?_⟩
  intro v
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [Code.plus,Weave.Machine.reached]
  apply Timing.sticky
  change Weave.input _=[]
  exact (Weave.empty _).mpr e

/-- This equality holds for every binary tape, including a tape
outside the controller compiler. The charge counts long outputs. -/
theorem exhaustion (h : 0<P.length) (e : Ends (boundary P w) j) :
    ∃k, ((machine P).state (false,w) k).2=[] ∧
      j=40*w.length+8*(P.length-1)*tally P (false,w) k := by
  obtain ⟨k,t⟩ := ((machine P).terminal (false,w)).mp e.terminal
  refine ⟨k,t,?_⟩
  have g := e.unique (last h t)
  rwa [show reserve (false,w)=40*w.length by simp [reserve,mass];omega] at g

def candidate (P w : Word) (k : Nat) := 5*w.length-4+(P.length-1)*k
def date (P w : Word) (k : Nat) := 8*candidate P w k+2

theorem progression (p w : Word) (k : Nat) :
    date p w (k+1)=date p w k+8*(p.length-1) := by
  rw [date,date,candidate,candidate,Nat.mul_succ]
  omega

theorem terminalWindow (h : 0<P.length) (e : Ends (boundary P w) (j+30)) :
    ∃k,j=date P w k := by
  obtain ⟨k,_,v⟩ := exhaustion h e
  have u : 0<w.length := by
    by_cases z : w=[]
    · subst w
      have q := (e 0).mp rfl
      omega
    exact List.length_pos_iff.mpr z
  refine ⟨tally P (false,w) k,?_⟩
  rw [date,candidate]
  rw [Nat.mul_assoc 8] at v
  omega

theorem sampled (a : Approaches P w) (h : 0<P.length) :
    (∃i,Triple (boundary P w) (date P w i)) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨i,e⟩;exact Triple.sound h _ e
  intro e
  obtain ⟨j,t⟩ := (a e).warning h
  obtain ⟨i,rfl⟩ := terminalWindow h ((a.thirty h j).mp t)
  exact ⟨i,warn_triple t⟩

end Rule30.DoubleRelay.Bobbin.Track.Stride
