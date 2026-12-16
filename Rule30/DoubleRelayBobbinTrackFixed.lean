import Rule30.DoubleRelayBobbinUniversal
import Rule30.DoubleRelayBobbinTrackBinaryCost

/-! A single, fully specified eight-phase table for all finite
two-counter programs. The row observer is the existing moving Queue
observer, with its parameters fixed independently of each instance. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Fixed
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def P : Word := Binary.payload Universal.program
def source : CTS.Program := Binary.source Universal.program
def encoding : Encoding := Rotor.Front.Pair.Compass.Queue.code source

def start (x : Nat) : Two.Config (Fin Universal.size) := ⟨Universal.entry,x,0⟩
def tape (x : Nat) := Binary.input Universal.program (start x)

theorem eight : source.size=8 := rfl

theorem nonempty : P≠[] := by
  rw [←List.length_pos_iff,P,Binary.payload,Alphabet.program_length]
  exact Alphabet.size_pos _ _

theorem rules : List.ofFn source.rules=Shape.appendants P := rfl

theorem total : ((List.ofFn source.rules).map List.length).sum=8*P.length+56 :=
  Shape.total P

theorem size_bound : ((List.ofFn source.rules).map List.length).sum≤55653601027071032 := by
  have h := Binary.appendants_bound Universal.program
  have b : 8*Binary.payloadBound Universal.size+56=55653601027071032 := by
    rw [Universal.size_eq];decide +kernel
  exact Nat.le_trans h (Nat.le_of_eq b)

theorem blank : encoding.left.bits=[false] ∧ encoding.right.bits=[false] := ⟨rfl,rfl⟩

def report (x : Row) :=
  ∃ m t,Rotor.Front.Pair.Compass.Queue.Report 8
    (Rotor.Front.Pair.Compass.Queue.data source).length x m t

theorem correspondence (w : Word) :
    report (encoding.row w) ↔ Halts CTS.next CTS.halted (CTS.initial source w) :=
  (Rotor.Front.Pair.Compass.Queue.observer source w).symm

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

def input : Word := tape (Universal.number p s)

theorem correct :
    Halts CTS.next CTS.halted (CTS.initial source (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Binary.correct Universal.program (start (Universal.number p s))).trans (Universal.fixed p s)

theorem moving :
    report (encoding.row (input p s)) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (correspondence _).trans (correct p s)

end Rule30.DoubleRelay.Bobbin.Track.Fixed
