import Rule30.PentaFive
import Rule30.DoubleRelayBobbinUniversal

/-! A single five-phase cyclic tag system with a computable input
encoding for all finite two-counter machines. -/
namespace Rule30.Penta.Fixed
open DoubleRelay.Bobbin
set_option Elab.async false

def source := Five.source Universal.program

def start (x : Nat) : Two.Config (Fin Universal.size) := ⟨Universal.entry,x,0⟩
def tape (x : Nat) := Five.input Universal.program (start x)

theorem five : source.size=5 := rfl

theorem rules : List.ofFn source.rules =
    [[true,false,false,false,false],[true,false],[true,false,false,false,false],[false],
      Binary.encode (Five.payload Universal.program)] :=
  Five.rules Universal.program

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

def input := tape (Universal.number p s)

theorem correct :
    Halts CTS.next CTS.halted (CTS.initial source (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Five.correct Universal.program (start (Universal.number p s))).trans (Universal.fixed p s)

end Rule30.Penta.Fixed
