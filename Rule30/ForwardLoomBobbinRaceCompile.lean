import Rule30.ForwardLoomBobbinRaceWrite
import Rule30.CyclicScanBobbinCircuitAdapt
import Rule30.CyclicScanBobbinCircuitVerdict

/-! Supply every site of a Bobbin Boolean circuit with an actual
race of independent integers. One common time bound suffices.
The installation never evaluates an integer comparison. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
open HiddenTile.Ivy.Fifo (Word line)
variable {ι : Type} {u : Tape} {k : Nat} {b : Bool}

def signalAt (n i j : Nat) := adapt (2*n+4) (race i j)

theorem detected (n i j : Nat) (a : i≤n) (c : j≤n) :
    Runs (2*n+12) (signalAt n i j) (pulse (decide (i≤j))) :=
  adapted (b:=decide (i≤j)) (arbitrary i j n a c)

/-- Route a generated pulse to any one residue. This use of a
constant board only supplies the gate wiring. -/
def direct (k : Nat) (r : Digit) (u : Tape) :=
  values (fun _ : Unit => true) (route k r (fixed 0 u))

theorem directed (h : Runs k u (pulse b)) (r : Digit) :
    Runs (k+3) (direct k r u) (choose r b) := by
  apply routed
  rw [fixed,onWire.read,Input.read,if_pos rfl,lift]
  exact h

def order (σ : ι → Nat) (p : ι × ι) : Bool := decide (σ p.1≤σ p.2)

def cost (n : Nat) := 2*n+15

def attach (n : Nat) (σ : ι → Nat) (pin : Pin (ι × ι)) :=
  match pin.wire with
  | .bit c => lift (cost n) (choose pin.digit c)
  | .site p => direct (2*n+12) pin.digit (signalAt n (σ p.1) (σ p.2))

def mount (n : Nat) (σ : ι → Nat) (x : Board (ι × ι)) := x.flatMap (attach n σ)

variable {σ : ι → Nat} {n : Nat}

theorem attach_runs (h : ∀i,σ i≤n) (p : Pin (ι × ι)) :
    Runs (cost n) (attach n σ p) (choose p.digit (p.wire.read (order σ))) := by
  rw [attach]
  cases p.wire with
  | bit c => exact delayed _ _
  | site i => exact directed (detected n _ _ (h i.1) (h i.2)) _

theorem programmed (h : ∀i,σ i≤n) (x : Board (ι × ι)) :
    Runs (cost n) (mount n σ x) (values (order σ) x) := by
  induction x with
  | nil => exact Runs.neutral _
  | cons p x ih =>
    rw [mount,List.flatMap_cons,←mount,values,List.flatMap_cons,←values]
    exact (attach_runs h p).append ih

def input (n : Nat) (σ : ι → Nat) (x : Board (ι × ι)) := pack (mount n σ x)

theorem wiring (h : ∀i,σ i≤n) (x : Board (ι × ι)) :
    read (input n σ x) (stamp (input n σ x) (2+cost n))=scan 0 (tape (order σ) x) := by
  rw [scanned]
  exact recorded (programmed h x)

theorem thereafter (h : ∀i,σ i≤n) (x : Board (ι × ι)) (k : Nat) :
    let w := input n σ x
    let y := tape (order σ) x
    read w (stamp w (2+cost n+k))=read y (stamp y k) := by
  dsimp only
  rw [exact,turns.add,←exact,wiring h,exact]

theorem decides (h : ∀i,σ i≤n) (g : Formula (ι × ι)) :
    (∃t,line source (input n σ g.test) t=[]) ↔ g.value (order σ)=true := by
  rw [halt,Depth.drop _ (2+cost n),←exact,wiring h,←halt]
  exact g.decides _

theorem batch (h : ∀i,σ i≤n) (d : Nat) (gs : List (Formula (ι × ι)))
    (l : ∀g∈gs,g.depth≤d) :
    let w := input n σ (Formula.batch d gs)
    read w (stamp w (2+cost n+3*d))=⟨0,Formula.signals (order σ) gs⟩ := by
  dsimp only
  rw [thereafter h,exact,scanned]
  exact (Formula.grouped (order σ) gs l).done

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Race
