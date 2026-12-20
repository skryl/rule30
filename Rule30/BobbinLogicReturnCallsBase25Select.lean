import Rule30.BobbinLogicReturnCallsBase25Pulse

/-! A six-sweep dispatch, a sixteen-sweep interval and another
six-sweep dispatch select an arbitrary word for each of three cases.
Every passive unit returns unchanged during these 28 sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
open Drift (Sends convert realizes)
open Tail (idle)
set_option Elab.async false
set_option maxRecDepth 24000

def early (m : Mode) := m.getD false

def signal (m : Mode) := pulse (early m) ++ idle 16 ++ pulse m.isNone

theorem through (m : Mode) : Sends (signal m) [2] (signal m) [2] :=
  ((neutral (early m)).thenRun (Tail.fixed 16)).thenRun (neutral m.isNone)

def start (m : Mode) := (trail m).take 28
def stop (m : Mode) := (leading m).tail.take 28

def intervalIn (last b : Bool) :=
  wire last (((trail (some b)).drop 6).take 16) (idle 16)
def intervalOut (last b : Bool) :=
  wire last (idle 16) (((leading (some b)).drop 7).take 16)

def liveIn (last : Bool) :=
  wire last (((trail (some true)).drop 22).take 6) (pulse false)
def liveOut (last : Bool) :=
  wire last (pulse false) (((leading (some true)).drop 23).take 6)

def localChoice (last b : Bool) (f : Mode → Tape) :=
  if b then convert (liveIn last) (liveOut last) (f (some true))
  else step last true (fun i => if i then f none else f (some false))

def connect (last b : Bool) (f : Mode → Tape) :=
  convert (intervalIn last b) (intervalOut last b) (localChoice last b f)

def choose3 (last : Bool) (f : Mode → Tape) :=
  step last false (fun b => connect last b f)

theorem prefixChoice (last b : Bool) (f : Mode → Tape) :
    Sends (source last false b ++ intervalIn last b) (choose3 last f)
      (sink last false b ++ intervalOut last b) (localChoice last b f) := by
  have k : (intervalIn last b).length=(intervalOut last b).length := by
    cases last <;> cases b <;> rfl
  exact (route last false b (fun i => connect last i f)).thenRun (realizes _ _ _ k)

theorem dispatch (last : Bool) (f : Mode → Tape) (m : Mode) :
    Sends (wire last (start m) (signal m)) (choose3 last f)
      (wire last (signal m) (stop m)) (f m) := by
  have g (b : Bool) := (prefixChoice last false f).thenRun
    (route last true b (fun i => if i then f none else f (some false)))
  have r : (liveIn last).length=(liveOut last).length := by cases last <;> rfl
  have j := (prefixChoice last true f).thenRun (realizes _ _ (f (some true)) r)
  cases m with
  | none => cases last <;> exact g true
  | some b =>
    cases b
    · cases last <;> exact g false
    cases last <;> exact j

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
