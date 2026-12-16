import Rule30.CyclicScanBobbinCircuitWire

/-! Compile any finite list of Boolean formulas into one binary Bobbin tape before the inputs are known. Its generated FIFO equals the entire requested residue list and write cursor. At the following generation the full original binary tape agrees as well. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {ι : Type} {k : Nat}

abbrev Program (ι : Type) := List (Formula ι)

def evaluate (σ : ι → Bool) (gs : Program ι) : Word := gs.map (Formula.value σ)

def rows (k : Nat) (r : Digit) : Program ι → Board ι
  | [] => []
  | g::gs => route (3*k) r (g.layout k) ++ rows k (r+1) gs

def code (k : Nat) (gs : Program ι) :=
  rows k 0 gs ++ fixed (3*k+2) (List.replicate (gs.length%5) 3)

def depth : Program ι → Nat
  | [] => 0
  | g::gs => max g.depth (depth gs)

def compile (gs : Program ι) := code (depth gs) gs
def rounds (gs : Program ι) := 3*depth gs+3
def seed (σ : ι → Bool) (gs : Program ι) := tape σ (compile gs)
def launch (σ : ι → Bool) (gs : Program ι) := stamp (seed σ gs) (rounds gs)
def nextDate (σ : ι → Bool) (gs : Program ι) := stamp (seed σ gs) (rounds gs+1)

theorem rawLength (σ : ι → Bool) (gs : Program ι) :
    (seed σ gs).length=5*(compile gs).length := size σ _

theorem multiplex (σ : ι → Bool) (r : Digit) (gs : Program ι) (h : depth gs≤k) :
    Runs (3*k+3) (values σ (rows k r gs)) (scan r (evaluate σ gs)).ones := by
  induction gs generalizing r with
  | nil => exact Runs.neutral _
  | cons g gs ih =>
    rw [depth] at h
    rw [rows,values.append,evaluate,List.map_cons,scan]
    exact (routed (g.correct σ (k:=k) (by omega)) _).append (ih _ (by omega))

theorem launchAt (σ : ι → Bool) (gs : Program ι) :
    read (seed σ gs) (launch σ gs)=scan 0 (evaluate σ gs) := by
  rw [launch,exact,seed,scanned,compile,code,rounds]
  have a := multiplex σ 0 gs (Nat.le_refl _)
  have b := joined σ _ _ a (List.replicate (gs.length%5) 3)
  rw [b,advance,pre,List.append_nil]
  have f : phase (gs.length%5)=(scan 0 (evaluate σ gs)).write := by
    rw [show (0:Digit)=phase 0 from rfl,scan.write,Nat.zero_add,evaluate,List.length_map]
    apply Fin.ext
    change gs.length%5%5=gs.length%5
    omega
  rw [f]

theorem allGenerations (σ : ι → Bool) (gs : Program ι) (m : Nat) :
    read (seed σ gs) (stamp (seed σ gs) (rounds gs+m))=
      read (evaluate σ gs) (stamp (evaluate σ gs) m) := by
  rw [exact,turns.add,←exact,←launch,launchAt,exact]

theorem rawNext (σ : ι → Bool) (gs : Program ι) :
    line source (seed σ gs) (nextDate σ gs)=
      line source (evaluate σ gs) gs.length := by
  have d := produced (evaluate σ gs) 0
  rw [Nat.zero_add,show line source (evaluate σ gs) 0=evaluate σ gs from rfl] at d
  have e : (evaluate σ gs).length=gs.length := List.length_map _
  rw [e] at d
  rw [nextDate,stamp,produced,←launch,launchAt,d]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
