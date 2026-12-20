import Rule30.BobbinLogicReturnCallsUpdate

/-! Remove the head while sending its bit across the surviving
queue. An arbitrary appendant and arbitrary new controls appear
in the same twelve sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
open HiddenTile.Ivy.Fifo (Word takeOne)
open Drift (Sends convert realizes)
open Cell (bit)
set_option Elab.async false

def enter (b : Bool) : Tape := [0,0,2,1]++arrive b++westEnd
def leave (b : Bool) : Tape := [0,0,2]++depart b++eastEnd

theorem pop (b : Bool) : Sends (enter b) (bit b) (leave b) [] := by
  cases b <;> exact ⟨rfl,rfl⟩

def start := convert westLead [0,0,2,1] bridge

theorem front (b : Bool) : Sends (westPath b) start (enter b) [] := by
  exact ((realizes westLead [0,0,2,1] _ rfl).thenRun (align b)).thenRun (Sends.empty westEnd)

def post (last : Bool) (f : Pairing) :=
  convert [0,0,2] (if last then [0,0,0] else eastLead)
    ([3,3,3,3]++pair (fun b => convert eastEnd (if last then [1,1,0] else eastEnd) (f b 0)))

theorem respond (last b : Bool) (f : Pairing) :
    Sends (leave b) (post last f) (if last then exit b else eastPath b) (f b 0) := by
  let r : Tape := if last then [1,1,0] else eastEnd
  have a := (restore b).join (choose b fun d => convert eastEnd r (f d 0))
  rw [List.nil_append] at a
  have c := realizes eastEnd r (f b 0) (by cases last <;> rfl)
  cases last
  · exact ((realizes [0,0,2] eastLead _ rfl).thenRun a).thenRun c
  exact ((realizes [0,0,2] [0,0,0] _ rfl).thenRun a).thenRun c

def suffix : Nat → Pairing → Code
  | 0,f => place (post true f) (fun _ => [])
  | n+1,f => place (post false f) (east false n (later f))

theorem keep (b : Bool) (ys : Word) (f : Pairing) :
    Sends (leave b) (row (suffix ys.length f) ys) (exit b) (row (f b) ys) := by
  cases ys with
  | nil => exact respond true b f
  | cons y ys =>
    exact ((respond false b f).join (eastHold b y)).join
      (right false b ys (later f))

def dispatch (n : Nat) (f : Pairing) := place start (suffix n f)

theorem run (b : Bool) (ys : Word) (f : Pairing) :
    turns (load (dispatch ys.length f) (b::ys)) 12=load (f b) ys := by
  have y := ((front b).join (pop b)).join (keep b ys f)
  have g := Scale.closes (i:=westPath b) (p:=0) (q:=0)
    (a:=start++bit b++row (suffix ys.length f) ys) (by rw [y.1];cases b <;> rfl)
  rw [y.2,show (westPath b).length=12 by cases b <;> rfl] at g
  exact g

def append : Nat → Word → Code → Code
  | 0,w,f => place (row f w) (fun _ => [])
  | n+1,w,f => place (f 0) (append n w (tail f))

theorem appended (ys w : Word) (f : Code) :
    row (append ys.length w f) ys=row f (ys++w) := by
  induction ys generalizing f with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append,row,row]
    exact congrArg (fun u => f 0++bit y++u) (ih (tail f))

def put (n : Nat) (w : Bool → Word) (f : Pairing) :=
  dispatch n fun b => append n (w b) (f b)

theorem writes (b : Bool) (ys : Word) (w : Bool → Word) (f : Pairing) :
    turns (load (put ys.length w f) (b::ys)) 12=load (f b) (ys++w b) := by
  rw [put,run,load,appended];rfl

def tag (n : Nat) (w : Word) (f : Pairing) :=
  put n (fun b => if b then w else []) f

theorem tick (b : Bool) (ys w : Word) (f : Pairing) :
    turns (load (tag ys.length w f) (b::ys)) 12=load (f b) (takeOne w (b::ys)) := by
  rw [tag,writes,takeOne]
  cases b <;> simp

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Memory.Shift
