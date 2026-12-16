import Rule30.QueueDialStrikeWrites
import Rule30.CouplerRankRead

/-! The two cells at the leading edge carry OR over a blank interval. Three fixed cells then transfer it to one output, with an input-free lower drive. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
open HiddenTile
set_option maxRecDepth 4096

def leads (x : Row) (r : Int) : Bool := x r || x (r+1)
def aperture (x : Row) (j : Int) : Prop := x j=false ∧ x (j+1)=true ∧ x (j+2)=true

variable {x y : Row} {j : Int}

theorem carry (r : Int) (t : Nat) (h : ∀i,r-2*↑t≤i → i<r → x i=false) :
    leads (frame x t) (r-2*↑t)=leads x r := by
  induction t generalizing x r with
  | zero => simp [Ruler.origin]
  | succ t ih =>
    have q : ∀i,r-2-2*↑t≤i → i<r-2 → frame x 1 i=false := by
      intro i l u
      rw [HiddenTile.advance,Ruler.origin,h _ (by omega) (by omega),h _ (by omega) (by omega),
        h _ (by omega) (by omega)];rfl
    rw [show r-2*↑(t+1:Nat)=r-2-2*↑t by omega,Nat.add_comm t 1,Ruler.add,ih _ q]
    rw [leads,leads,HiddenTile.advance,HiddenTile.advance x 0,Ruler.origin,
      show r-2+2=r by omega,show r-2+1+1=r by omega,show r-2+1+2=r+1 by omega,
      h _ (by omega) (by omega),h _ (by omega) (by omega)]
    cases x r <;> cases x (r+1) <;> rfl

theorem aperture.step (h : aperture x j) :
    frame x 1 j=true ∧ frame x 1 (j+1)=false ∧
    frame x 1 (j+2)= !leads x (j+3) := by
  simp only [HiddenTile.advance,Ruler.origin,localRule,leads,
    show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,show j+2+1=j+3 by omega,
    show j+2+2=j+3+1 by omega,h.1,h.2.1,h.2.2]
  cases x (j+3) <;> cases x (j+3+1) <;> decide

theorem aperture.send (h : aperture x j) : frame x 2 j=leads x (j+3) := by
  rw [HiddenTile.advance,h.step.1,h.step.2.1,h.step.2.2]
  cases leads x (j+3) <;> rfl

theorem aperture.lower (h : aperture x j) (e : ∀i<j+3,y i=x i) :
    aperture y j ∧ ∀i<j,frame y 2 i=frame x 2 i := by
  have g : aperture y j :=
    ⟨(e _ (by omega)).trans h.1,(e _ (by omega)).trans h.2.1,
      (e _ (by omega)).trans h.2.2⟩
  have q (i : Int) (l : i<j+2) : frame y 1 i=frame x 1 i := by
    by_cases p : i<j
    · rw [HiddenTile.advance,HiddenTile.advance x 0,Ruler.origin,Ruler.origin,
        e _ (by omega),e _ (by omega),e _ (by omega)]
    rcases (show i=j ∨ i=j+1 by omega) with rfl|rfl
    · rw [h.step.1,g.step.1]
    rw [h.step.2.1,g.step.2.1]
  refine ⟨g,?_⟩
  intro i l
  rw [HiddenTile.advance,HiddenTile.advance x 1,q _ (by omega),q _ (by omega),q _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
