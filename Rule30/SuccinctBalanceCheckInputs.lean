import Rule30.SuccinctBalanceCheckRun

/-! At the update clock five adjacent cells encode three independently chosen registers and the zero test. Neither the schedule nor the register inputs use the outcome. -/
namespace Rule30.Succinct.Charge.Check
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
variable {y : Row} {p q a b e u : Bool} {m f : Nat} {w : List Bool}

def lane (a b e z : Bool) : Nat → Bool
  | 0 => !(b ^^ e)
  | 1 => b ^^ (a && z)
  | 2 => true
  | 3 => z
  | _ => a ^^ !z

def package (z : Nat) := pack (fun i => z.testBit (31-i)) 32
def launched (a b e : Bool) := Rings.advance (active false) (package (state false true a b e))
def frontier (a b e : Bool) := evolve (Growth.Range.pack (launched a b e) 30) 18

set_option maxHeartbeats 18000000
set_option maxRecDepth 40000

theorem five (a b e : Bool) :
    ∀i : Fin 5, Growth.Range.readCell (frontier a b e) (31-i.val)=
      (lane a b e true i.val, !lane a b e true i.val) ∧
    (Drive.walk (Selector.code false true a b e) 449).testBit i.val=lane a b e false i.val := by
  cases a <;> cases b <;> cases e <;> decide +kernel

theorem line (h : Selector.Holds y false true a b e) (l : contact m=total w) :
    Rings.Strip (Ruler.frame (coupled w y true) (contact m)) 2021 (30+2)
      (package (state false true a b e)) := by
  intro i hi
  change Ruler.frame (coupled w y true) (contact m) (-↑(2021+i:Nat))=_
  rw [package,pack_bit,decide_eq_true (show i<32 from hi),Bool.true_and,
    show (-↑(2021+i:Nat):Int)= -2021-↑i by omega]
  have z := atClock (u:=true) (m:=m) (w:=w) (f:=0) h (.inr (by omega)) i (by omega)
  unfold right at z
  exact z

theorem gather (h : Selector.Holds y false true a b e) (w : List Bool)
    (i : Nat) (v : i<5) :
    right (coupled (pad w) y true) (tick w.length) (-2052+↑i)=lane a b e (trigger w) i := by
  have g := five a b e ⟨i,v⟩
  cases f : trigger w
  · have r := late f
    have d := atClock (u:=true) (m:=loops w.length) (w:=pad w) (f:=23)
      h (.inr (by omega)) (31-i) (by omega)
    rw [show (-2021:Int)-↑(31-i:Nat)= -2052+↑i by omega,
      show 31-(31-i)=i by omega] at d
    exact d.trans g.2
  obtain ⟨l,ev⟩ := early f
  have r := (live (pad w) (load y)).2.active
  rw [←Ruler.add,←phase,←l,(awake _).1,ev] at r
  have z := (line h l).apply r
  rw [←Ruler.add,show (Rings.Pilot.Route.Runner.Product.Checker.active false).length=5 by decide] at z
  have u := extract (fromStrip (m:=30) z) 18 (31-i) (by omega) _ g.1
  have d (x : Row) (t : Nat) : Ruler.frame x t=right x t := by unfold right;rfl
  rw [d,←add,show (-↑(2021:Nat):Int)-↑(31-i:Nat)= -2052+↑i by omega] at u
  exact u

end Rule30.Succinct.Charge.Check
