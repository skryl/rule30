import Rule30.SuccinctBalanceCheckStage

/-! Certify a common timed sequence of four two-entry tables for both outcomes of an arithmetic zero test. -/
namespace Rule30.Succinct.Charge.Check.Switching
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker hiding right
open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth (triple)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open WriteChain.Select.Bank.Vote hiding seed
open WriteChain.Switch.Register (right start advance add)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
attribute [local irreducible] Rule30.run right

open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge hiding phase
open WriteChain.Select.Bank.Vote.East.Ruler.Program hiding start same
open Drive.Return hiding start
open Rule30.Plan.Packed (pack pack_bit)
attribute [local irreducible] Drive.cell
open Selector (Machine)
set_option maxRecDepth 10000
namespace Router.Series
open Rings.Pilot.Route hiding right
open Runner.Product (Pairs dot)
open Selector
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open LampStop.Carrier29 hiding start

abbrev Tape := List (Nat × Nat)

def scan (p : Nat) (b : Bool) : Nat → Nat → Tape → Bool
  | _,_,[] => true
  | f,i,(w,j)::v => stage p b f i w j && scan p b (f+w+2) (i+3) v

def performs (x : Row) : Nat → Int → Tape → Prop
  | _,_,[] => True
  | t,a,(w,j)::v => fired x a t w j ∧ performs x (t+w+2) (a-3) v

def duration : Tape → Nat
  | [] => 0
  | (w,_)::v => w+2+duration v

def result (s : Bool) (v : Tape) :=
  v.foldl (fun a p => Relay.applyBit (table p.2) a) s

variable {x : Row} {n t p f i : Nat} {b : Bool} {a : Int} {v : Tape}

theorem correctScan (h : Faithful x n t p b) (l : 1≤i) (g : scan p b f i v=true) :
    performs x (t+f) (-↑n-↑i) v := by
  induction v generalizing i f with
  | nil => exact True.intro
  | cons d v ih =>
    obtain ⟨w,j⟩ := d
    rw [scan,Bool.and_eq_true] at g
    rw [performs,show t+f+w+2=t+(f+w+2) by omega,
        show (-↑n:Int)-↑i-3= -↑n-↑(i+3:Nat) by omega]
    exact ⟨executeStage h l g.1,ih (by omega) g.2⟩

theorem performs.output (h : performs x t a v) :
    right x (t+duration v) (a-3*↑v.length)=result (right x t a) v := by
  induction v generalizing t a with
  | nil => simp [duration,result]
  | cons d v ih =>
    obtain ⟨w,j⟩ := d
    rw [performs] at h
    rw [duration,List.length_cons,show t+(w+2+duration v)=t+w+2+duration v by omega,
      show a-3*↑(v.length+1:Nat)=a-3-3*↑v.length by omega,ih h.2,h.1.step]
    rfl

def script (u d : Nat) : Tape :=
  [(d%16,u/64),(d/16%16,u/16%4),(d/256%16,u/4%4),(d/4096%16,u%4)]
def verify (u p d : Nat) :=
  let a := script u d
  check p false 28 40 false && check p true 28 40 true &&
  scan p false 28 40 a && scan p true 28 40 a

theorem startFour {u d : Nat} (e : verify u p d=true) (h : Faithful x n t p b) :
    right x (t+28) (-↑n-40)=b ∧ performs x (t+28) (-↑n-40) (script u d) := by
  simp only [verify,Bool.and_eq_true] at e
  cases b
  · exact ⟨h 28 40 false e.1.1.1,correctScan (i:=40) h (by decide) e.1.2⟩
  exact ⟨h 28 40 true e.1.1.2,correctScan (i:=40) h (by decide) e.2⟩

end Router.Series

end Rule30.Succinct.Charge.Check.Switching
