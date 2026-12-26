import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerStation

/-! Balanced groups preserve the unbounded incoming count
as a residual while successively rewriting a live state. A selected
pair of independent literals acts as NAND at two fixed coordinates
relative to the first departure on the stationary sampling grid. -/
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
set_option maxRecDepth 2600
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

open Rearm (West)
namespace Station

abbrev Table := Nat → Bool × Bool

/-- p, 1, q, 1, 0. Neither a product nor a complement of the data is loaded. -/
def program (z : Table) : RingScan.Tape := fun i =>
  match i%5 with
  | 0 => (z (i/5)).1
  | 1 => true
  | 2 => (z (i/5)).2
  | 3 => true
  | _ => false

theorem word (z : Table) (j : Nat) :
    program z (5*j)=(z j).1 ∧ program z (5*j+1)=true ∧
    program z (5*j+2)=(z j).2 ∧ program z (5*j+3)=true ∧
    program z (5*j+4)=false := by
  simp only [program,show 5*j%5=0 by omega,show 5*j/5=j by omega,
    show (5*j+1)%5=1 by omega,show (5*j+2)%5=2 by omega,
    show (5*j+2)/5=j by omega,show (5*j+3)%5=3 by omega,
    show (5*j+4)%5=4 by omega]
  simp

theorem stage (z : Table) (j : Nat) (h : bit (program z) false (5*j)=false) :
    let f := bit (program z) false
    let p := (z j).1
    let q := (z j).2
    f (5*j+1)=p ∧ f (5*j+2)=(!p) ∧ f (5*j+3)=(p&&q) ∧
    f (5*j+4)=(!(p&&q)) ∧ f (5*j+5)=false := by
  obtain ⟨l,m,n,r,s⟩ := word z j
  dsimp only
  have a : bit (program z) false (5*j+1)=(z j).1 := by rw [bit,h,l];simp [Logic.output]
  have b : bit (program z) false (5*j+2)=(!(z j).1) := by rw [bit,a,m];simp [Logic.output]
  have c : bit (program z) false (5*j+3)=((z j).1 && (z j).2) := by
    rw [bit,b,n];simp [Logic.output]
  have d : bit (program z) false (5*j+4)=(!((z j).1 && (z j).2)) := by
    rw [bit,c,r];simp [Logic.output]
  exact ⟨a,b,c,d,by rw [bit,s];simp [Logic.output]⟩

theorem price (z : Table) (j : Nat) :
    bit (program z) false (5*j)=false ∧ total (program z) false (5*j)=2*j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨a,b,c,d,e⟩ := stage z j ih.1
    rw [Nat.mul_succ]
    refine ⟨e,?_⟩
    rw [total,total,total,total,total,ih.2,a,b,c,d,e]
    cases (z j).1 <;> cases (z j).2 <;> simp <;> omega

theorem displacement (z : Table) (j : Nat) : address (program z) false (5*j)=1577*j := by
  have h := balance (program z) false (5*j)
  rw [(price z j).2] at h
  omega

theorem paired (z : Table) (j : Nat) :
    bit (program z) false (5*j+2)=(!(z j).1) ∧
    total (program z) false (5*j+2)=2*j+1 := by
  have h := price z j
  have d := stage z j h.1
  refine ⟨d.2.1,?_⟩
  rw [total,total,h.2,d.1,d.2.1]
  cases (z j).1 <;> simp

variable {w : List Bool} {j m : Nat}

theorem andSignal (z : Table) (l : w.length=203*m)
    (e : 1577*j=3416*m+w.count true) :
    let x := seed false w (panel.stock (program z))
    let p := (z j).1
    let q := (z j).2
    Pair.Signal x (ray (5*j+2)+763) 16 (tick (5*j)+54600) (some (p&&q)) := by
  have f := endless panel (program z) false l (5*j+2)
  have d : panel.delay (program z) false (5*j+2)=
      26593*(5*j+2)+841*total (program z) false (5*j+2) := rfl
  rw [d,(paired z j).1,(paired z j).2,
    show 1470+29*(3416*m+w.count true)+(26593*(5*j+2)+841*(2*j+1))=
      tick (5*j)+54027 by unfold tick;omega] at f
  have y := writeAt (b:=program z (5*j+2)) (by omega) f (header _ _ _ _)
  rw [(word z j).2.2.1,Logic.output,Bool.not_not] at y
  exact y

theorem nand (z : Table) (l : w.length=203*m)
    (e : 1577*j=3416*m+w.count true) :
    let x := seed false w (panel.stock (program z))
    let t := tick (5*j)
    let p := (z j).1
    let q := (z j).2
    (∀i<5*j,sample x i=cold) ∧ sample x (5*j)≠cold ∧
      run x t (-606)=true ∧ run x (t+573) (-796)=(!p) ∧
      run x (t+54600) (-18921)=(!(p&&q)) := by
  have f := arrival l ((displacement z j).trans e)
  have u := price z j
  have g := stage z j u.1
  have y := (andSignal z l e).contact.1
  rw [Ruler.frame,show (1-↑(ray (5*j+2)+763:Nat):Int)+↑(tick (5*j)+54600:Nat)=
    -18921 by unfold ray tick;omega] at y
  exact ⟨f.1,f.2.1,by rw [f.2.2.1,u.1];rfl,by rw [f.2.2.2.2,g.1],y⟩

end Station

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
