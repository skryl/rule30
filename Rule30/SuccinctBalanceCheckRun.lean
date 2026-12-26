import Rule30.SuccinctBalanceCheckCount

/-! A finite physical row with fixed tails. The same selector computes its address and reply every round before an arbitrary length zero test selects a new update. -/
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

def board (w : List Bool) (p q a b e : Bool) :=
  coupled (pad w) (Selector.board p q a b e) true
def control (x : Row) (j : Nat) := right x (8192*j+128) (-2035)
def reply (x : Row) (j : Nat) := right x (8192*j+2239) (-2052)

theorem extent (w : List Bool) (p q a b e : Bool) :
    (∀i : Int,i< -2054 → board w p q a b e i=false) ∧
    (∀i : Int,19+↑(145145*(w.length+1029):Nat)≤i →
      board w p q a b e i=Wall.eastern 0 i) ∧
    ∀i,Wall.eastern 0 (i+35)=Wall.eastern 0 i := by
  refine ⟨?_,?_,Wall.rightPeriod 0⟩
  · intro i l
    unfold board
    rw [show i=i+2019-2019 by omega,west _ _ _ _ (by omega),advance,start]
    simp [Selector.board,Drive.install,show i+2019< -33 by omega,
      show i+2019+1< -33 by omega,show i+2019+2< -33 by omega,localRule]
  intro i l
  apply Rings.Pilot.Route.Runner.Product.Checker.right
  rw [Rings.Pilot.Route.Runner.Product.Checker.length,size]
  have g := (bounds w.length).2
  unfold width at g
  omega

theorem lower (w : List Bool) : contact (loops w.length)≤total (pad w) := by
  cases h : trigger w
  · have g := late h;omega
  rw [(early h).1];exact Nat.le_refl _

theorem controls (h : Selector.Holds y p q a b e) (w : List Bool) (j : Nat)
    (l : j≤loops w.length) :
    control (coupled (pad w) y true) j=Selector.command p q := by
  have g := lower w
  unfold contact at g
  unfold control
  rw [show (-2035:Int)= -16-2019 by decide,history h.beacon (neighbor h) (.inr (by omega))
    _ (by decide),show 1+(8192*j+128)=8192*j+129 by omega]
  exact (Selector.periodic h j).control

theorem reads (h : Selector.Holds y p q a b e) (w : List Bool) (j : Nat)
    (l : j<loops w.length) :
    reply (coupled (pad w) y true) j=(e ^^ Selector.select (Selector.command p q) a b) := by
  have g := lower w
  unfold contact at g
  unfold reply
  rw [show (-2052:Int)= -33-2019 by decide,history h.beacon (neighbor h) (.inr (by omega))
    _ (by decide),show 1+(8192*j+2239)=8192*j+2240 by omega]
  have v := (Selector.periodic h j).read
  rw [(Selector.periodic h j).control] at v
  exact v

theorem program (w : List Bool) (p q a b e : Bool) :
    let x := board w p q a b e
    let m := loops w.length
    (∀j,j≤m → control x j=Selector.command p q) ∧
    (∀j,j<m → reply x j=(e ^^ Selector.select (control x j) a b)) ∧
    run x (tick w.length) (-2048+↑(tick w.length))=
      (a ^^ (if trigger w then control x m else true)) := by
  have h := Selector.loaded p q a b e
  refine ⟨controls h w,?_,?_⟩
  · intro j l
    exact (reads h w j l).trans <|
      congrArg (fun z => e ^^ Selector.select z a b) (controls h w j (by omega)).symm
  have r := branch h w
  rw [←controls h w (loops w.length) (Nat.le_refl _)] at r
  unfold right at r
  exact r

end Rule30.Succinct.Charge.Check
