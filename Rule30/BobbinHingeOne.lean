import Rule30.BobbinHingeZero

/-! Eight cursor values for the original high command. -/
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

theorem onePath : act (digits .one) (inlet .one)=outlet .one := by
  rw [digits,code,←trace_eq]
  decide +kernel


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
