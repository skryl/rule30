import Rule30.BobbinHingeWindow

/-! Exact cursor history after a low is changed to a high on the selected sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 14000000

open Fifo.Gear.Counter.Exit (trace_eq)

theorem rise : act (digits .up) (inlet .up)=outlet .up := by
  rw [digits,code,←trace_eq]
  decide +kernel


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
