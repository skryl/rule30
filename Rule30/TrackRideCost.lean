import Rule30.TrackRideSource

/-! The command cost belongs to the cyclic tag system. The
parallel raw orbit has a different time scale. -/
namespace Rule30.TrackRide
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackGraft (machine table code payload)
set_option Elab.async false
set_option maxRecDepth 4000

def commands (d : Nat) (w : Word) := 120*2^d+8*(letter w 0).toNat

variable {d : Nat} {w : Word}

theorem prefix_cost (l : w.length=2^d*3) :
    Weave.clock table (false,w) (d+1)+60=120*2^d := by
  induction d generalizing w with
  | zero =>
    rw [TrackGraft.table,TrackGraft.machine,Track.Timing.clock_succ,
      Track.Timing.sweep_cost _ _ _ (by decide),Weave.clock,l]
    simp
  | succ d ih =>
    rw [Nat.pow_succ] at l
    have e : (Track.thin w).length=2^d*3 := by rw [Track.thin_length,l];omega
    rw [TrackGraft.table,TrackGraft.machine,Track.Timing.clock_succ,
      Track.Timing.sweep_cost _ _ _ (by decide),Track.halve,
      show decide (w.length%2=1)=false by rw [decide_eq_false (by omega)],
      show (if false then _ else 0:Nat)=0 from if_neg (by decide),
      ←TrackGraft.machine,←TrackGraft.table,Nat.pow_succ]
    have a := ih e
    omega

theorem cost (l : w.length=2^d*3) (q : letter w (index d)=false) :
    Weave.clock table (false,w) (d+3)=commands d w := by
  have p := prefix_cost l
  rw [TrackGraft.table,Weave.clock,Weave.Machine.simulated,result l,q,Weave.clock,
    Weave.Machine.simulated,paired l,pair,q,←TrackGraft.table,commands]
  have t (a : Bool) : Weave.cost table (true,[a,false])=40+8*a.toNat := by
    cases a <;> decide +kernel
  rw [t,show Weave.cost table (true,out false)=20 by decide +kernel]
  omega

theorem exhausted (l : w.length=2^d*3) (t : Nat) :
    CTS.halted (iterateSource CTS.next (source w) t) ↔
      letter w (index d)=false ∧ commands d w≤t := by
  constructor
  · intro g
    have q := (halts l).mp ⟨t,g⟩
    refine ⟨q,Nat.le_of_not_gt (fun a => ?_)⟩
    rw [←cost l q] at a
    exact Track.Timing.before_clock payload (false,w) (d+3) a g
  rintro ⟨q,r⟩
  rw [start,show t=Weave.clock machine.compile (false,w) (d+3)+(t-commands d w) by
    rw [←TrackGraft.table,cost l q,Nat.add_sub_of_le r],Code.plus,Weave.Machine.reached,
    show machine.state (false,w) (d+3)=_ from recurrent l 0,q]
  exact Track.Timing.sticky (c:=Weave.start machine.compile (loop false)) rfl _

theorem elapsed (l : w.length=2^d*3) (q : letter w (index d)=false) :
    Code.elapsed (source w) (2*d+6)=commands d w := by
  apply Nat.le_antisymm (TrackGraft.counted ((exhausted l _).mpr ⟨q,Nat.le_refl _⟩) _)
  apply ((exhausted l _).mp _).2
  rw [Code.source,show 2*d+6=2*(d+3+0) by omega]
  have h := recurrent l 0
  rw [q] at h
  rw [reached (r:=false) (v:=[]) h]
  rfl

end Rule30.TrackRide
