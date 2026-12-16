import Rule30.DoubleRelayBobbinDiagonalPower
import Rule30.DoubleRelayBobbinDiagonalTrack
import Rule30.DoubleRelayBobbinUniversalRecover
import Rule30.DoubleRelayBobbinScriptSource

/-! The short interpreter consumes the decoded source table and state
directly. Its script has one row per instruction of that table. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal
set_option Elab.async false

def script (n : Nat) :=
  match Universal.recover n with
  | ⟨_,_,none⟩ => False
  | ⟨_,p,some s⟩ => Halts CTS.next CTS.halted
      (CTS.initial Script.source (Script.input p s))

def scriptRow (n : Nat) :=
  match Universal.recover n with
  | ⟨_,_,none⟩ => False
  | ⟨_,p,some s⟩ => Script.report (Script.board p s)

theorem scriptModel : Models script := by
  intro m p s
  rw [script,Universal.roundTrip]
  exact Script.fixed p s

theorem scriptRowModel : Models scriptRow := by
  intro m p s
  rw [scriptRow,Universal.roundTrip]
  exact Script.moving p s

variable {m : Nat} (d : Fin m → Two.Instr (Fin m)) (e : Fin m) (a : Answer m)

theorem compact :
    Obstruction d e a script ∧ Obstruction d e a scriptRow :=
  ⟨modelObstruction d e a scriptModel,modelObstruction d e a scriptRowModel⟩

theorem powerTrack :
    PowerObstruction d e a binary ∧ PowerObstruction d e a binaryRow ∧
    PowerObstruction d e a twin ∧ PowerObstruction d e a twinRow :=
  ⟨powerObstruction d e a binaryModel,powerObstruction d e a binaryRowModel,
    powerObstruction d e a twinModel,powerObstruction d e a twinRowModel⟩

theorem powerScript :
    PowerObstruction d e a script ∧ PowerObstruction d e a scriptRow :=
  ⟨powerObstruction d e a scriptModel,powerObstruction d e a scriptRowModel⟩

end Rule30.DoubleRelay.Bobbin.Diagonal
