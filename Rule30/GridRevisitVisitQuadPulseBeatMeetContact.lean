import Rule30.GridRevisitVisitQuadPulseBeatMeetGain

/-!
The last 26-trit word and a live toggle meet at the same three neighboring sites. At tick 40 the raw output is the conjunction of still running and the toggle. Only the first 26 trits are assumed in either case.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet
open Three (East western)
open Ruler (frame)
open Field.Machine (Fixed.supply Fixed.start)

def trigger (a : Bool) := if a then (stack 4).reverse.take 26 else fence
def Contact (x : Row) (r : Nat) (a b : Bool) :=
  western x (r+28)=a ∧ western x (r+29)=(!b) ∧ western x (r+30)=(!b)
def force (x : Row) (r : Nat) (z : Bool) : Row := fun i => if i= -↑r then z else x i

variable {x : Row} {a b : Bool} {r : Nat}

private theorem table : ∀a b : Bool,
    let u := computed (trigger a) 39 (word b)
    u.testBit 28=a ∧ u.testBit 29=(!b) ∧ u.testBit 30=(!b) := by
  decide +kernel

theorem sense (e : East x 4) (hr : 2≤r)
    (h : Shows x r (trigger a)) (d : Holds (western x) r b) :
    Contact (frame x 39) r a b := by
  let n := 16+56*2
  let y := Fixed.supply 2 false (western x)
  obtain ⟨v,q⟩ := Fixed.start 2 false (western x)
  have l : (trigger a).length=26 := by cases a <;> rfl
  have f := collect e v.pulses q h hr (by omega)
  have g : ∀j,j<36 → drop y (n+r) j=(word b).testBit j := by
    rw [Rec.split,q]
    exact d
  have eq := shadow e v.pulses q (t:=39) (by decide)
  have cell (j : Nat) (l₁ : 28≤j) (l₂ : j<36) :
      western (frame x 39) (r+j)=(computed (trigger a) 39 (word b)).testBit j := by
    rw [←eq,drop,←Nat.add_assoc]
    exact knownWidth f g (by omega) _ (by omega) l₂
  obtain ⟨u,m,z⟩ := table a b
  exact ⟨(cell 28 (by decide) (by decide)).trans u,(cell 29 (by decide) (by decide)).trans m,
    (cell 30 (by decide) (by decide)).trans z⟩

theorem Contact.output (h : Contact x r a b) :
    western (frame x 1) (r+30)=(a && b) := by
  unfold Contact western at h
  rw [western,Three.drift x 0,Ruler.origin,
    show (-↑(r+30:Nat)+1:Int)= -↑(r+29:Nat) by omega,
    show (-↑(r+30:Nat)+2:Int)= -↑(r+28:Nat) by omega,h.2.2,h.2.1,h.1]
  cases a <;> cases b <;> rfl

theorem Contact.write (h : Contact x r a b) (z : Bool) :
    western (frame (force x (r+28) z) 1) (r+30)=(z && b) := by
  apply Contact.output (a:=z) (b:=b)
  exact ⟨if_pos rfl,(if_neg (by omega : (-↑(r+29:Nat):Int)≠ -↑(r+28:Nat))).trans h.2.1,
    (if_neg (by omega : (-↑(r+30:Nat):Int)≠ -↑(r+28:Nat))).trans h.2.2⟩

end Quad.Pulse.Beat.Toggle.Meet

end Rule30.Grid.Revisit.Visit
