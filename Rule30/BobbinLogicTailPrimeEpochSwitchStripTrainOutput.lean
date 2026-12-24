import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainPhysical
import Rule30.BobbinLogicTailPrimeEpochSwitchStripDispatch

/-! A single input-independent physical readout during the selected
instruction. The enable bit need not be known to locate this cell. -/
namespace Rule30.WriteChain.Strip.Head.Train

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem sample : ∀e d : Bool,
    allTails 5 (fun v => same (pack (register e d++v)) 10 7 [d])=true := by
  decide +kernel

theorem contact (e d : Bool) (v : Word) :
    atBit (forward (pack (register e d++v)) 10) 7=d := by
  have g := certified (v:=pack (register e d++v.take 5)) (t:=10) (i:=7) (b:=[d])
    (by simp only [List.length_cons,List.length_nil];omega) (checked (sample e d) v)
  have q : (pack (register e d++v)).take (8+10)=pack (register e d++v.take 5) := rfl
  rw [List.take_drop,show 7+[d].length=8 by rfl,←q,forward_take] at g
  have h := congrArg (fun w => atBit w 0) g
  change atBit (((forward (pack (register e d++v)) 10).take 8).drop 7) 0=d at h
  rw [bit_drop,atTake _ (by decide : 7+0<8)] at h
  exact h

theorem output (n : Nat) (e d : Bool) (v : Word) :
    Rule30.run (row n e d v) (8*n+34) (8*↑n+32)=result e d n := by
  obtain ⟨w,h⟩ := held e d v n
  have p := orbit (pins e d++v) (3+n) 0
  rw [line,h] at p
  have a := (p.forward 10).2 7
  rw [←run_add,contact,show 8*(3+n)+10=8*n+34 by omega,
    show (2:Int)*↑(4*(3+n):Nat)+1+↑(7:Nat)=8*↑n+32 by omega] at a
  exact a

end Rule30.WriteChain.Strip.Head.Train
