import Rule30.TrackGraftLimit

/-! The alarm family. There are 2^d independently chosen even
letters, with a common odd letter. Low groups reach the empty
tape on the last measured generation. High groups run forever
at the source. Their physical generation comparison has finite
horizon, while their alarm exclusion has no time bound. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackBrake (phase clock)
set_option Elab.async false

def prepare : Word → Word
  | [] => []
  | [a] => [a]
  | a::b::w => a::false::prepare (b::w)

private theorem prepared (a : Bool) (w : Word) :
    (prepare (a::w)).length%2=1 ∧ Track.thin (prepare (a::w))=a::w := by
  induction w generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [prepare,List.length_cons,List.length_cons,Track.thin,(ih b).2]
    have h := (ih b).1
    exact ⟨by omega,rfl⟩

theorem accessible (v : Data) (l : 0<v.length) :
    Code.epoch (CTS.initial (Weave.program table) (Weave.input (prepare (unpack v)))) 2=input v := by
  change Code.epoch (Weave.start machine.compile (false,prepare (unpack v))) (2*1)=_
  have h : machine.turn (false,prepare (unpack v))=(true,unpack v) := by
    have a : 0<(unpack v).length := by rw [unpack_length];omega
    cases e : unpack v with
    | nil => rw [e] at a;contradiction
    | cons b w =>
      unfold machine
      rw [Track.halve,(prepared b w).1,(prepared b w).2]
      rfl
  rw [Weave.at_round,Weave.Machine.simulated,Weave.Machine.state,Weave.Machine.state,h]
  rfl

theorem counted {q : CTS.Program} {c : CTS.Config q} {n : Nat}
    (h : CTS.halted (iterateSource CTS.next c n)) (i : Nat) : Code.elapsed c i≤n := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Code.elapsed]
    by_cases e : Code.elapsed c i+(Code.epoch c i).tape.length≤n
    · exact e
    have u := Track.Timing.before_generation (Code.epoch c i) (t:=n-Code.elapsed c i) (by omega)
    rw [←Code.source,←Code.plus,Nat.add_sub_of_le ih] at u
    exact False.elim (u h)

variable {d : Nat}

theorem Group.date (g : Group d) (b : g.bit=false) :
    Code.elapsed (input g.pairs) (2*d+4)=g.commands := by
  apply Nat.le_antisymm (counted ((g.exhausted g.commands).mpr ⟨b,Nat.le_refl _⟩) _)
  have a := g.literal_command (2*d+4) (Nat.le_refl _)
  dsimp only at a
  rw [show phase (2*d+4)=false by unfold phase;rw [decide_eq_false (by omega)],
    show clock (2*d+4)=endTime d by unfold endTime TrackBrake.stop clock;omega,
    g.empty.mpr b] at a
  exact ((g.exhausted _).mp a.symm).2

theorem Group.correct (g : Group d) :
    alarm.eventually (install.row (unpack g.pairs)) ↔ Halts CTS.next CTS.halted (input g.pairs) :=
  ⟨fun ⟨t,h⟩ => ((g.times t).mp h).2,fun h => ⟨endTime d,(g.times _).mpr ⟨rfl,h⟩⟩⟩

theorem Group.realized (g : Group d) :
    let x := install.row (unpack g.pairs)
    let c := input g.pairs
    readInput (relative x d) (d+1) g.pairs.length=c.tape ∧
    (∀j,j≤2*d+4 → snapshot (relative x d) (d+1) (clock j) g.pairs.length (phase j)=
      (iterateSource CTS.next c (Code.elapsed c j)).tape) ∧
    (∀t,alarm.fires (run x t) ↔ t=387+168*d ∧ Halts CTS.next CTS.halted c) ∧
    (∀n,CTS.halted (iterateSource CTS.next c n) ↔ g.bit=false ∧ g.commands≤n) := by
  have a : endTime d=387+168*d := by unfold endTime TrackBrake.stop clock;omega
  exact ⟨g.raw,g.literal_command,fun t => by rw [←a];exact g.times t,g.exhausted⟩

end Rule30.TrackGraft
