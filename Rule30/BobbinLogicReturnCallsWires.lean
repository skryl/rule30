import Rule30.BobbinLogicReturnCallsBus

/-! The addressed cell is a single present or absent high.
Every unaddressed bit is preserved on both possible histories. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
open Drift (Sends convert realizes)
open Cell (bit)
set_option Elab.async false

def westLead : Tape := [0,0,0,0]
def eastLead : Tape := [1,1,1]
def westEnd : Tape := [1,1]
def eastEnd : Tape := [1,1,1]

def westPath (b : Bool) := westLead++pulse b++westEnd
def eastPath (b : Bool) := eastLead++pulse b++eastEnd
def address (b : Bool) : Tape := [0,2,0,1]++arrive b++westEnd
def response (b : Bool) : Tape := [0,2,0]++depart b++eastEnd
def exit (b : Bool) : Tape := [0,0,0]++pulse b++[1,1,0]

theorem westHold (b d : Bool) :
    Sends (westPath b) (bit d) (westPath b) (bit d) := by
  cases b <;> cases d <;> exact ⟨rfl,rfl⟩

theorem eastHold (b d : Bool) :
    Sends (eastPath b) (bit d) (eastPath b) (bit d) := by
  cases b <;> cases d <;> exact ⟨rfl,rfl⟩

theorem readBit (b : Bool) :
    Sends (address b) (bit b) (response b) (bit b) := by
  cases b <;> exact ⟨rfl,rfl⟩

def westCode (active : Bool) (f : Bool → Tape) :=
  let next := pair fun b => convert westEnd westEnd (f b)
  if active then convert westLead [0,2,0,1] (next++bridge)
  else convert westLead westLead next

theorem westRoute (active b : Bool) (f : Bool → Tape) :
    Sends (westPath b) (westCode active f)
      (if active then address b else westPath b) (f b) := by
  have h := choose b fun d => convert westEnd westEnd (f d)
  cases active
  · exact ((realizes westLead westLead _ rfl).thenRun h).thenRun (realizes _ _ _ rfl)
  have y := h.join (align b)
  rw [List.append_nil] at y
  exact ((realizes westLead [0,2,0,1] _ rfl).thenRun y).thenRun (realizes _ _ _ rfl)

def eastCode (first last : Bool) (f : Bool → Tape) :=
  let next := pair fun b => convert eastEnd (if last then [1,1,0] else eastEnd) (f b)
  convert (if first then [0,2,0] else eastLead) (if last then [0,0,0] else eastLead)
    (if first then [3,3,3,3]++next else next)

theorem eastRoute (first last b : Bool) (f : Bool → Tape) :
    Sends (if first then response b else eastPath b) (eastCode first last f)
      (if last then exit b else eastPath b) (f b) := by
  let r : Tape := if last then [1,1,0] else eastEnd
  have h := choose b fun d => convert eastEnd r (f d)
  have a := (restore b).join h
  rw [List.nil_append] at a
  have c := realizes eastEnd r (f b) (by cases last <;> rfl)
  cases first <;> cases last
  · exact ((realizes eastLead eastLead _ rfl).thenRun h).thenRun c
  · exact ((realizes eastLead [0,0,0] _ rfl).thenRun h).thenRun c
  · exact ((realizes [0,2,0] eastLead _ rfl).thenRun a).thenRun c
  exact ((realizes [0,2,0] [0,0,0] _ rfl).thenRun a).thenRun c

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory
