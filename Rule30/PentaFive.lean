import Rule30.PentaCompiler
import Rule30.PentaCounter
import Rule30.PentaBinary

/-! Five binary appendants suffice for general finite two-counter
programs. The first four appendants are constants. Only the fifth
depends on the program, and no appendant depends on the input. -/
namespace Rule30.Penta.Five
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def payload : Tape := program (Counter.alphabet n) (Counter.controller p)
def digits := encode (Counter.alphabet n) (Counter.controller p) (Counter.input s)
def source := Binary.source (payload p)
def input := Binary.input (digits p s)

theorem five : (source p).size=5 := rfl

theorem rules : List.ofFn (source p).rules =
    [[true,false,false,false,false],[true,false],[true,false,false,false,false],[false],
      Binary.encode (payload p)] := rfl

theorem compiled :
    (∃ t, line (source p) (input p s) t=[]) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (Binary.correct (payload p) (digits p s)).trans
    ((compiler (Counter.alphabet n) Counter.member (Counter.legal p) (Counter.progress p s)).trans
      (Counter.correct p s))

theorem correct :
    Halts CTS.next CTS.halted (CTS.initial (source p) (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  compiled p s

end Rule30.Penta.Five
