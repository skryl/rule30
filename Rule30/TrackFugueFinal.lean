import Rule30.TrackFugueCert

/-! Entry point for the restricted recurrent language plus the
one-letter terminating control. Physical time is measured in raw
Rule 30 ticks, command time in single-bit cyclic-tag steps. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def family (z : Word) := z=[true] ∨ ∃w : Word,w≠[] ∧ z=letters w

theorem exact_times (z : Word) (h : family z) (t : Nat) :
    alarm.fires (run (install.row z) t) ↔ t=954 ∧ Halts CTS.next CTS.halted (input z) := by
  rcases h with rfl|⟨w,l,rfl⟩
  · rw [unique]
    exact ⟨fun e => ⟨e,36,exhausted.1⟩,And.left⟩
  exact iff_of_false (silent w l t) (fun f => l ((stops w).mp f.2))

theorem fixed_detector (z : Word) (h : family z) :
    alarm.eventually (install.row z) ↔ Halts CTS.next CTS.halted (input z) :=
  ⟨fun ⟨t,f⟩ => ((exact_times z h t).mp f).2,
   fun l => ⟨954,(exact_times z h 954).mpr ⟨rfl,l⟩⟩⟩

theorem elapsed (w : Word) (k : Nat) :
    Code.elapsed (start w) (2*k)=224*w.length*k ∧
    Code.elapsed (start w) (2*k+1)=224*w.length*k+64*w.length := by
  have f (j : Nat) : (Code.epoch (start w) (2*j)).tape.length=64*w.length := by
    rw [at_X]
    exact (cost _).1.trans (by rw [size])
  induction k with
  | zero => exact ⟨rfl,by rw [Code.elapsed,f];rfl⟩
  | succ k ih =>
    have g : (Code.epoch (start w) (2*k+1)).tape.length=160*w.length := by
      rw [at_Y,(cost _).2,size]
    have x : Code.elapsed (start w) (2*(k+1))=224*w.length*(k+1) := by
      rw [Nat.mul_succ,Code.elapsed,ih.2,g,Nat.mul_succ];omega
    exact ⟨x,by rw [Code.elapsed,x,f]⟩

theorem commands (w : Word) (k : Nat) :
    let x := install.row (letters w)
    let t := clock k
    let n := 224*w.length*k
    (scanX (run x t) t w.length,scanY (run x (t+145)) (t+145) w.length)=
      ((iterateSource CTS.next (start w) n).tape,
       (iterateSource CTS.next (start w) (n+64*w.length)).tape) := by
  dsimp only
  rw [scans,←Code.source,←Code.source,(elapsed w k).1,(elapsed w k).2]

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

/-- Phase four is reached by an ordinary phase-zero source prefix.
The physical generation proof begins at phase four. -/
theorem accessible (a : Bool) (w : Word) :
    Code.epoch (CTS.initial (Weave.program table) (Weave.input (prepare (a::w)))) 2=
      input (a::w) := by
  change Code.epoch (Weave.start machine.compile (false,prepare (a::w))) (2*1)=_
  have h : machine.turn (false,prepare (a::w))=(true,a::w) := by
    unfold machine
    rw [Track.halve,(prepared a w).1,(prepared a w).2]
    rfl
  rw [Weave.at_round,Weave.Machine.simulated,Weave.Machine.state,Weave.Machine.state,
    h]
  rfl

end Rule30.TrackFugue
