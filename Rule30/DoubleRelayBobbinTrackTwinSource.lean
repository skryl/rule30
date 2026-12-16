import Rule30.DoubleRelayBobbinTrackTwin
import Rule30.DoubleRelayBobbinTrackFixed

/-! A second compiler with smaller appendants at the price of a longer
starting word. Both compilers use the eight raw rules of Track.Shape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Twin
open HiddenTile.Ivy.Fifo (Word)
open Weave.Counter (Program)
set_option Elab.async false

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

def payload := (symbols n).program (controller p)
def source : CTS.Program := Shape.table (payload p)
def word := (symbols n).input (controller p) (compact s)
def input := Weave.input (word p s)

theorem eight : (source p).size=8 := rfl

theorem correct :
    Halts CTS.next CTS.halted (CTS.initial (source p) (input p s)) ↔
    Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,t⟩ := compact_correct p s
  exact ((symbols n).correct _ (nonempty p) (present s) safe).trans t

theorem moving :
    Weave.QueueRun.report (machine (payload p))
      (Weave.QueueRun.seed (machine (payload p)) (word p s)) ↔
    Halts (Two.step p) (Two.stopped p) s :=
  (Weave.QueueRun.decoded _ _).trans (correct p s)

theorem program_bound :
    (payload p).length≤16*(symbols n).B*(3*(1+20*(symbols n).B)) := by
  rw [payload,Alphabet.program_length,Alphabet.size]
  exact Nat.mul_le_mul_left _ ((symbols n).capacity_tight _ (r:=2) (fun b x => small p x b))

namespace Fixed

def P : Word := payload Universal.program
def program := source Universal.program
def seed := input Universal.program (Universal.initial p s)
def row := (Rotor.Front.Pair.Compass.Queue.code program).row (seed p s)
def report := Weave.QueueRun.report (machine P)

theorem nonempty : P≠[] := by
  rw [←List.length_pos_iff,P,payload,Alphabet.program_length]
  exact Alphabet.size_pos _ _

theorem base : (symbols Universal.size).B=65536 := by
  rw [Universal.size_eq,Alphabet.B,Alphabet.h]
  change 2^(Nat.log2 19415+1+1)=65536
  have t : Nat.log2 19415 = 14 := by
    have h : 14 ≤ Nat.log2 19415 := (Nat.le_log2 (by decide)).mpr (by decide)
    have k : Nat.log2 19415 < 15 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  rw [t]

theorem total : ((List.ofFn program.rules).map List.length).sum=8*P.length+56 :=
  Shape.total P

theorem size_bound : ((List.ofFn program.rules).map List.length).sum≤32985373999160 := by
  have h := program_bound Universal.program
  rw [base] at h
  rw [total,P]
  omega

theorem correct :
    Halts CTS.next CTS.halted (CTS.initial program (seed p s)) ↔
    Halts (Two.step p) (Two.stopped p) s :=
  (Twin.correct Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

theorem moving :
    report (row p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (Twin.moving Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

end Fixed
end Rule30.DoubleRelay.Bobbin.Track.Twin
