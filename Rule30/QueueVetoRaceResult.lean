import Rule30.QueueVetoRaceWord

/-! One stationary race on four two-pin programs. A single shared
detector watches every tick beginning with zero. The compact reader
is used to identify the generated contacts and has no role in the
race itself. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def readout (x : Row) (t : Nat) := run x t 17
def alarm (x : Row) := Monitor.accepts (readout x)
def wins (x : Row) := ∃u,Monitor.Won (readout x) u true

variable (a b i j : Bool)

theorem settled :
    Monitor.Won (column a b i j) (completion a b i j-10) (expected a b i j) :=
  (decides a b i j).word (by cases a <;> cases b <;> cases i <;> cases j <;> decide)

theorem causal :
    Monitor.accepts (column a b i j) ↔
    Halts CTS.next CTS.halted (second a b (a ^^ i) (b ^^ j)) :=
  (decides a b i j).exact.trans (continuation a b _ _).symm

theorem plainColumn : column a b false false=readout (row a b) := by
  funext t
  rw [column,natural,readout]

theorem ordinary :
    Monitor.Decides (readout (row a b)) (completion a b false false) (answer a b) := by
  have h := decides a b false false
  rw [plainColumn,expected,Bool.xor_false,Bool.xor_false] at h
  exact h

theorem words :
    Monitor.Won (readout (row a b)) (completion a b false false-10) (answer a b) := by
  have h := settled a b false false
  rw [plainColumn,expected,Bool.xor_false,Bool.xor_false] at h
  exact h

theorem exactAlarm :
    alarm (row a b) ↔ Halts CTS.next CTS.halted (initial a b) :=
  (ordinary a b).exact.trans (halts a b).symm

theorem exactRace :
    wins (row a b) ↔ Halts CTS.next CTS.halted (initial a b) := by
  rw [halts]
  constructor
  · rintro ⟨u,h⟩
    exact ((words a b).unique h).2
  intro h
  exact ⟨_,h ▸ words a b⟩

theorem rejection (h : answer a b=false) :
    ¬Halts CTS.next CTS.halted (initial a b) ∧
    (∀t>completion a b false false,
      Monitor.read (readout (row a b)) t=.done false) ∧
    completion a b false false<later a b ∧ bare (row a b) (later a b) := by
  refine ⟨fun u => Bool.false_ne_true (h.symm.trans ((halts a b).mp u)),?_,aliasPresent a b h⟩
  intro t l
  have g := (ordinary a b).2
  rw [h] at g
  exact Monitor.forever g l

end Rule30.QueueVeto.Race
