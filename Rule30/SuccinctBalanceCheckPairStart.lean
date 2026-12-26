import Rule30.SuccinctBalanceCheckPairGate

/-! Use the generated nonzero decision in any binary operation on an independent second bit. Read both outputs on the same orbit. -/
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
namespace Router.Scroll
open Selector
open Rule30.Complexity.Stride
open Rings.Pilot.Route.Runner.Product (Pairs dot)

open LampStop.Carrier29 hiding start
open Rule30.RingScan.Carry
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open Rings.Pilot.Route hiding right
open Runner
open Dial.FourBit.Port
open ForwardLoom.Bobbin.Relay.Shadow.Control (drop)
set_option maxHeartbeats 7200000


namespace PairGate

def payload (g : Nat) (b : Bool) : RingScan.Tape :=
  fun i => (field g false b).testBit (i+2)

theorem unchanged (g : Nat) (a b : Bool) :
    header (payload g b) a=(field g a b).testBit := by
  have ha : a.toNat≤1 := by cases a <;> decide
  funext i
  cases i with
  | zero =>
    rw [header,field,pairCode,Nat.testBit_to_div_mod]
    cases a <;> simp <;> omega
  | succ i =>
    cases i with
    | zero =>
      rw [header,field,pairCode,Nat.testBit_to_div_mod]
      simp
      omega
    | succ i =>
      rw [header,payload,Nat.testBit_add _ i 2,Nat.testBit_add _ i 2]
      congr 1
      unfold field pairCode
      simp
      omega

def width (g : Nat) := 6+3*(table g).1
def edgeAt (g k : Nat) := (-↑(ray k):Int)-↑(width g)+1
def startAt (w : List Bool) (v : Pairs) (b : Bool) (g : Nat) : Row := fun i =>
  if i<edgeAt g v.length then false else
    Scroll.line (payload g b) w (Runner.Product.pairOps v) i

theorem extent (w : List Bool) (v : Pairs) (b : Bool) (g : Fin 16) :
    let x := startAt w v b g.val
    (∀i : Int,i< -↑(ray v.length)-35 → x i=false) ∧
    (∀i : Int,19+↑(715*(w.length+6):Nat)≤i → x i=Wall.eastern 0 i) ∧
    ∀i,Wall.eastern 0 (i+35)=Wall.eastern 0 i := by
  have bound := (gates g false false).2.1
  refine ⟨fun i h => by rw [startAt,if_pos (by unfold edgeAt width;omega)],?_,Wall.rightPeriod 0⟩
  intro i l
  obtain ⟨s,_,e,q⟩ := size w
  rw [startAt,if_neg (by unfold edgeAt;omega),Scroll.line,
    Wall.rightFrom (j:=0) _ _ (by omega) i (by omega)]
  unfold Wall.eastern
  rw [show (i-↑(715*span w.length:Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 by omega]

def location (m k : Nat) : Int := ↑(first m k)-↑(ray k)

theorem ready (w : List Bool) (v : Pairs) (b : Bool) (g : Nat) :
    Script.First (run (startAt w v b g) (first w.length v.length)) (location w.length v.length)
      (field g (Series.inputBit w v) b).testBit (width g) := by
  intro i l
  have h := congrFun (launchDot (payload g b) w v) i
  rw [unchanged] at h
  have e := Ruler.same (x:=startAt w v b g)
    (y:=Scroll.line (payload g b) w (Runner.Product.pairOps v)) (a:=edgeAt g v.length)
    (fun j r => by rw [startAt,if_neg (by omega)]) (first w.length v.length)
    (-↑(ray v.length+i:Nat)) (by unfold edgeAt;omega)
  rw [location,show (↑(first w.length v.length):Int)-↑(ray v.length)-↑i=
    -↑(ray v.length+i:Nat)+↑(first w.length v.length) by omega]
  exact e.trans h

theorem applyGate (w : List Bool) (v : Pairs) (b : Bool) (g : Fin 16) :
    let a := Series.inputBit w v
    let x := startAt w v b g.val
    let n := (table g.val).1
    let t := first w.length v.length+2*n
    let i := location w.length v.length-↑n
    Script.First (run x t) i (pairCode (out g.val a b) (keep g.val && b)).testBit 6 := by
  dsimp only
  rw [run_add]
  exact reach (gates g _ b).2.2 (ready w v b g.val)

end PairGate
end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
