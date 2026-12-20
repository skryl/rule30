import Rule30.BobbinLogicReturnPressureShortPair

/-! Read the real five-appendant source, indexed by its raw command
count. Exhaustion here refers only to that binary source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short
open HiddenTile.Ivy.Fifo (Word line)
open Tail (Program)
set_option Elab.async false
set_option maxRecDepth 16000

def literal (c : Program) (x y : Word) := Energy.literal 3 (board c x y).ones

theorem installed (c : Program) (x y : Word) :
    scan 0 (literal c x y)=board c x y := Energy.install _ _

theorem binary (c : Program) (x y : Word) (n : Nat) :
    let t := literal c x y
    Fifo.read t (stamp t n)=turns (board c x y) n := by
  dsimp only
  rw [Fifo.exact,installed]

variable (w : Bool → Word) (f : Bool → Program)

theorem selected (v : Tape) (b : Bool) (x y : Word) :
    let t := literal (plan w f v) (b::x) y
    Fifo.read t (stamp t (time w))=board (f b) x (y++w b) := by
  dsimp only
  rw [binary,consume]

theorem selectedPair (b : Bool) (x y : Word) :
    let t := literal (Pair.plan w f) (b::x) y
    Fifo.read t (stamp t (Pair.time w))=board (f b) x (y++w b) := by
  dsimp only
  rw [binary,Pair.consume]

theorem changed (target : Program) (y : Word) :
    let t := literal (plan w f (target.middle++target.last)) [] y
    Fifo.read t (stamp t (time w))=board target y.reverse [] := by
  dsimp only
  rw [binary,flip]

theorem drained : ∃t,line Bobbin.source (literal (plan w f []) [] []) t=[] := by
  rw [Fifo.halt]
  exact ⟨time w,by rw [installed,stop]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short
