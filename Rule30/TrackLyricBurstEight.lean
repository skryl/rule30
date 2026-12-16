import Rule30.TrackLyricBurst
import Rule30.TrackLyricCycle

/-! Fixed experiment on the eight editable latch words a0b0c.
The raw three-cell table is an explicit finite replay hypothesis.
The target here is the queue at command 200, not eventual halting. -/
namespace Rule30.TrackLyric.Burst
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def input (a b c : Bool) := Weave.input [a,false,b,false,c]
def short (a b c : Bool) := (line Cycle.program (input a b c) 200).length=8

theorem source : ∀a b c,short a b c ↔ (a || b || c)=false := by
  unfold short
  decide +kernel

def patch (a b c : Bool) := Sender.patch (input a b c) []
def row (a b c : Bool) := install.row (patch a b c)

/-- These are the three local readings made by track_lyric_burst.py.
The first pair is adjacent. The final bit is eight ticks later. -/
def Replay := ∀a b c,
  run (row a b c) 593396 168=(!(a || b || c) || (a && (b == c))) ∧
  run (row a b c) 593396 169=true ∧
  run (row a b c) 593404 165=(a || b || c)

theorem agrees (h : Replay) (a b c : Bool) :
    trip (row a b c)=true ↔ short a b c := by
  obtain ⟨l,_,r⟩ := h a b c
  rw [trip,l,r,source]
  cases a <;> cases b <;> cases c <;> decide

theorem alarm (h : Replay) (a b c : Bool) (t : Nat) :
    Interrupt.marker (row a b c) t ↔ t=70515 ∧ short a b c :=
  (terminal (patch a b c) t).trans (and_congr Iff.rfl (agrees h a b c))

theorem schedule (h : Replay) (a b c : Bool) (t : Nat) :
    Penta.Toll.East.StrikeGrid.single (row a b c) t ↔
      ∃k,t=524288*k+70515 ∧ (k=0 ∨ ¬short a b c) := by
  refine (pulse (patch a b c) t).trans ?_
  apply exists_congr
  exact fun _ => and_congr Iff.rfl (or_congr Iff.rfl
    (Bool.eq_false_iff.trans (not_congr (agrees h a b c))))

theorem perpetual (h : Replay) (a c : Bool) :
    (∀k,23≤(line Cycle.program (input a true c) k).length) ∧
    ∀t,Penta.Toll.East.StrikeGrid.single (row a true c) t ↔ ∃k,t=524288*k+70515 := by
  refine ⟨Cycle.never a false false c,fun t => ?_⟩
  simp [schedule h,source]

end Rule30.TrackLyric.Burst
