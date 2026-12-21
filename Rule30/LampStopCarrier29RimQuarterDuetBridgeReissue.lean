import Rule30.LampStopCarrier29RimQuarterDuetBridgeSeat
import Rule30.LampStopCarrier29RimQuarterDuetBridgePrefix
import Rule30.LampStopCarrier29RimQuarterDuetBridgeProgram

/-! The old countdown can run its bank again. At each guaranteed return,
the receiver drives an entire finite instruction sequence on its original
rays. The last such visit can take a different branch. The return bound is
exponential in physical width. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Reissue
open Rearm (Machine West)

def body (a : Bank) (p : Chain.Program) (s : RingScan.Tape) :=
  receiver (Return.body (expand a) (Chain.install false p s))
def width (a : Bank) (p : Chain.Program) := 1113+31344*a.length+Chain.size p
def ticks (a : Bank) (p : Chain.Program) := cost a+Chain.time false p
def answer (a : Bank) (p : Chain.Program) (b : Bool) :=
  code false (Chain.eval p (Return.tally b a))

variable {x y : Row} {n r c : Nat} {b d live edit : Bool} {s : RingScan.Tape}
    {a : Bank} {p : Chain.Program}

theorem whole (m : 2≤n) (g : Shows x (n+11) (source live edit))
    (h : West x (n+11)=body a p s) :
    Machine (frame x (ticks a p)) (n+11+width a p)
      (answer a p (live ^^ edit)) s := by
  obtain ⟨u,w⟩ := receive m g h
  have e := Return.runBank (by omega) u w
  rw [scaled,Bridge.width,←Ruler.add,
    show 148+(632+2839*(8*a.length))=cost a by unfold cost;omega] at e
  have f := Chain.through false p e
  rw [show Chain.mode false p=false by cases p <;> rfl,←Ruler.add,
    show n+210+(914+3918*(8*a.length))+Chain.size p=n+11+width a p by
      unfold width;omega] at f
  exact f

/-- Only the used prefix is required. The remaining western rays can
have arbitrary values throughout the old countdown. -/
theorem localRun (m : 2≤n) (g : Shows x (n+11) (source live edit))
    (h : Agree (West x (n+11)) (body a p s) (width a p+c)) :
    Partial (frame x (ticks a p)) (n+11+width a p) (answer a p (live ^^ edit)) s c := by
  have f := localCopy h
  have z : Keep (complete x (n+11) (body a p s)) x (n+11) := by
    intro i l
    exact (f i (by unfold width;omega)).symm
  apply restrict _ (whole m (z.shows g) (completed _ _ _))
  rw [Nat.add_assoc (n+11) (width a p) c]
  exact f

def due (a : Bank) (p : Chain.Program) (c k : Nat) := Period.roundsAt (width a p+c) k
def contact (a : Bank) (p : Chain.Program) (c k : Nat) := 464*due a p c k+8

/-- Ready at a later epoch. The intervention is optional and affects only
the earlier register's high operand at this visit. -/
theorem again (m : 2≤n) (h : Seat x n r b (Return.body (expand a) (Chain.install false p s)))
    (k c : Nat) (l : due a p c k≤r) :
    let z := frame x (contact a p c k)
    let bit := decide (due a p c k<r)
    z (-↑(n+10:Nat))=bit ∧
    ∀edit, Partial (frame (change z n edit) (ticks a p)) (n+11+width a p)
      (answer a p (bit ^^ edit)) s c := by
  obtain ⟨u,e⟩ := Period.returns h.working (width a p+c) k l
  have t : decide (0<r-Period.roundsAt (width a p+c) k)=decide (due a p c k<r) := by
    rw [decide_eq_decide,due]
    omega
  have g := (Tap.bits u false).2
  rw [Bool.xor_false,t] at g
  rw [contact,due,Ruler.add]
  refine ⟨g,fun edit => ?_⟩
  have f := drives u.data (Tap.front u) edit
  rw [t] at f
  apply localRun m f
  rw [Bridge.west]
  intro i hi
  exact (e i hi).trans (congrFun h.west _)

/-- The ordinary one-orbit result, in the initial machine frame. -/
theorem delayed (h : Machine x n (code d r) (place d a (Chain.install false p s)))
    (k c : Nat) (l : due a p c k≤r) :
    let j := due a p c k
    let t := base d+contact a p c k
    frame x t (-↑(n+9727:Nat))=decide (j<r) ∧
    Partial (frame x (t+ticks a p)) (n+span a+Chain.size p)
      (answer a p (decide (j<r))) s c := by
  have f := again (by omega) (mounted h) k c l
  have z := f.2 false
  rw [Bool.xor_false] at z
  dsimp only
  rw [Ruler.add x (base d) (contact a p c k),Ruler.add x (base d+contact a p c k),
    Ruler.add x (base d) (contact a p c k),
    show n+span a+Chain.size p=n+9717+11+width a p by unfold width span;omega]
  exact ⟨f.1,z⟩

end Reissue
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
