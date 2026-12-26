import Rule30.SuccinctBalanceCheckAction

/-! Six fixed high inputs and fewer than 1024 low pads align every finite word by length alone. A physical zero test then chooses between the existing selector and an unconditional flip. -/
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

def block (n : Nat) := (n+1009)/1024
def width (n : Nat) := 14+1024*block n
def loops (n : Nat) := 242+12383*block n
def pad (w : List Bool) :=
  List.replicate 6 true ++ w ++ List.replicate (width w.length-w.length) false
def trigger (w : List Bool) := decide (w.count true=0)
def tick (n : Nat) := contact (loops n)+23

theorem bounds (n : Nat) : n≤width n ∧ width n≤n+1023 := by
  unfold width block
  omega

theorem size (w : List Bool) : (pad w).length=20+1024*block w.length := by
  have l := (bounds w.length).1
  simp only [pad,List.length_append,List.length_replicate]
  unfold width at *
  omega

theorem mass (w : List Bool) : (pad w).count true=6+w.count true := by
  simp [pad,List.count_append,List.count_replicate]
  omega

theorem early (h : trigger w=true) :
    contact (loops w.length)=total (pad w) ∧ low ((pad w).count true)=false := by
  rw [trigger,decide_eq_true_eq] at h
  unfold total Rings.Pilot.Route.Runner.Product.Checker.date amount Rings.Pilot.Route.Runner.Product.Checker.low
  rw [mass,size,h]
  have r : (3416 * (20+1024*block w.length)+(6+0))%2≠1 := by omega
  rw [decide_eq_false r]
  refine ⟨?_,by decide⟩
  unfold contact loops
  change _=982+(58*(_/2)+453)
  omega

theorem late (h : trigger w=false) : contact (loops w.length)+52≤total (pad w) := by
  rw [trigger,decide_eq_false_iff_not] at h
  unfold contact loops total Rings.Pilot.Route.Runner.Product.Checker.date amount
  rw [mass,size]
  by_cases r : (3416 * (20+1024*block w.length)+(6+w.count true))%2=1
  · rw [decide_eq_true r]
    change _≤982+(58*(_/2)+505)
    omega
  rw [decide_eq_false r]
  change _≤982+(58*(_/2)+453)
  omega

theorem branch (h : Selector.Holds y p q a b e) (w : List Bool) :
    right (coupled (pad w) y true) (tick w.length) (-2048)=
      (a ^^ (if trigger w then Selector.command p q else true)) := by
  cases f : trigger w
  · rw [if_neg (by decide),Bool.xor_true]
    exact pending h (.inr (by have := late f;omega))
  rw [if_pos rfl]
  exact strike h (early f).1 (early f).2

theorem noSignal (h : Selector.Holds y p q a b e) (w : List Bool) :
    right (coupled (pad w) y false) (tick w.length) (-2048)=(!a) :=
  pending h (Or.inl rfl)

end Rule30.Succinct.Charge.Check
