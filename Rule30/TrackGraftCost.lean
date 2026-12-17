import Rule30.TrackGraftBoundary
import Rule30.DoubleRelayBobbinTrackTimingDrain

/-! Distinguish the source's command date from the physical
alarm date. The source time depends on every free letter. -/
namespace Rule30.TrackGraft
open DoubleRelay.Bobbin
open Track.Timing (mass ones)
set_option Elab.async false

variable {d : Nat}

def Group.commands (g : Group d) := 80*2^d+8*ones (unpack g.pairs)-20

theorem unpack_length (w : Data) : (unpack w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [show unpack (p::w)=p.1::p.2::unpack w from rfl,List.length_cons,List.length_cons,
      ih,List.length_cons,Nat.mul_succ]

theorem Group.finish (g : Group d) (b : g.bit=false) :
    machine.turn (true,unpack g.pairs)=(true,List.replicate (2^d) false) := by
  have s := g.stride (k:=1) (by omega)
  rw [Group.frame,b,Nat.sub_zero] at s
  exact s

theorem Group.exhausted (g : Group d) (n : Nat) :
    CTS.halted (iterateSource CTS.next (input g.pairs) n) ↔
      g.bit=false ∧ g.commands≤n := by
  have l := Nat.two_pow_pos d
  let s : Weave.State := (true,unpack g.pairs)
  let e := Weave.cost machine.compile s
  have a : e=40*2^d+8*ones (unpack g.pairs) := by
    rw [show e=Weave.cost (Track.machine payload).compile (true,unpack g.pairs) from rfl,
      Track.Timing.sweep_cost _ _ _ (by decide),unpack_length,g.count]
    simp [payload];omega
  by_cases b : g.bit=false
  · change Track.Timing.tape payload s n=[] ↔ _
    by_cases u : n<e
    · exact iff_of_false (Track.Timing.before_sweep _ _ u) (by unfold commands;omega)
    rw [Track.Timing.tape,show n=Weave.cost (Track.machine payload).compile s+(n-e) from
      (Nat.add_sub_of_le (Nat.le_of_not_gt u)).symm,Code.plus,Weave.step,Weave.Machine.exactly,
      show (Track.machine payload).turn s=_ from g.finish b,←Track.Timing.tape,
      Track.Timing.zero_first _ (by decide)]
    change 20*(2*2^d-1)≤n-e ↔ _
    rw [and_iff_right b,show Weave.cost (Track.machine payload).compile s=e from rfl]
    unfold commands
    omega
  exact iff_of_false (fun h => b (g.halts.mp ⟨n,h⟩)) (fun h => b h.1)

theorem Group.last_Y (g : Group d) (b : g.bit=false) :
    Code.epoch (input g.pairs) (2*d+3)=
      (⟨Weave.slot true,code true false⟩ : CTS.Config (Weave.program table)) := by
  rw [show 2*d+3=2*(d+1)+1 by omega,Code.epoch,input,table,Weave.at_round,
    Weave.Machine.simulated,g.stride (by omega),Group.frame,Nat.sub_self,b,Weave.first]
  rfl

end Rule30.TrackGraft
