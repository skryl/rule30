import Rule30.SuccinctBalanceCheckCurrent
import Rule30.SuccinctBalanceCheckDelay

/-! Mount the five-register controller. Its entire trajectory up to the population event and four resulting physical bits agree with the running-state instructions. -/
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

def Ready (y : Row) (v : Selector.State) :=
  Drive.Suffix y 0 (-35) (Selector.bits false false false true false v)
def mounted (y : Row) (w : List Bool) := coupled (align w) y true
def current (y : Row) (n : Nat) := Machine.state y (cycles n)

variable {y : Row} {v : Selector.State} {w : List Bool} {t j f : Nat}

theorem compare (h : Ready y v) (l : t≤total (align w)) (i : Int) (e : i≤ -2) :
    right (mounted y w) t (i-2019)=Drive.cell y (1+t) i := by
  have u : Selector.Holds y false false false true false := Selector.trim h
  rw [same]
  exact history u.beacon (neighbor u) (.inr l) i e

theorem walk (h : Ready y v) (l : time w.length+f≤total (align w))
    (i : Nat) (e : i≤36) :
    right (mounted y w) (time w.length+f) (-2021-↑i)=
      (Drive.walk (current y w.length).data (1772+f)).testBit (36-i) := by
  have g := Drive.Suffix.after (Machine.live h (cycles w.length)) (1772+f) (36-i)
  rw [show (-38:Int)+↑(36-i:Nat)= -2-↑i by omega] at g
  rw [show (-2021:Int)-↑i= -2-↑i-2019 by omega,compare h l _ (by omega),
    show 1+(time w.length+f)=8192*cycles w.length+(1772+f) by unfold time;omega]
  exact g

theorem strip (h : Ready y v) (w : List Bool) :
    Rings.Strip (Ruler.frame (mounted y w) (time w.length)) 2021 (35+2)
      (image (current y w.length)) := by
  intro i hi
  change Ruler.frame (mounted y w) (time w.length) (-↑(2021+i:Nat))=_
  rw [image,pack_bit,decide_eq_true (show i<37 from hi),Bool.true_and,
    show (-↑(2021+i:Nat):Int)= -2021-↑i by omega]
  have g := walk (w:=w) (f:=0) h (quiet w) i (by omega)
  unfold right at g
  exact g

theorem used (h : Ready y v) (w : List Bool) (i : Nat) (l : i<4) :
    right (mounted y w) (time w.length+26) (-2057+↑i)=
      digit (current y w.length) (trigger w) i := by
  have g := stages (current y w.length) ⟨i,l⟩
  cases e : trigger w
  · have d := late e
    have p := walk (w:=w) (f:=26) h (by omega) (36-i) (by omega)
    rw [show (-2021:Int)-↑(36-i:Nat)= -2057+↑i by omega,
      show 36-(36-i)=i by omega] at p
    exact p.trans g.2
  obtain ⟨d,b⟩ := early e
  have r := (live (align w) (load y)).2.active
  rw [←Ruler.add,←phase,←d,(awake _).1,b] at r
  have z := (strip h w).apply r
  rw [←Ruler.add,show (Rings.Pilot.Route.Runner.Product.Checker.active false).length=5 by decide] at z
  have a := extract (fromStrip (m:=35) z) 21 (36-i) (by omega) _ g.1
  have c (x : Row) (s : Nat) : Ruler.frame x s=right x s := by unfold right;rfl
  rw [c,←add,show (-↑(2021:Nat):Int)-↑(36-i:Nat)= -2057+↑i by omega] at a
  exact a

end Rule30.Succinct.Charge.Check.Switching
