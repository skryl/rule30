import Rule30.DrumPitchLogicIntakeDelayAffine

/-! A carrier with a spatial header. Repeating operation 11 alternates
two disjoint pairs of packets. At even boundaries they differ in just
the cell immediately following the common 19-cell header. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
open DrumMirror.Rail (Tape Held shift shifted)
open Packet
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def label (odd b : Bool) : Label :=
  if odd then (if b then 0 else 1) else (if b then 4 else 3)

theorem encoding : ∀b,label false b=entryState (mk (!b) true) ∧
    (word (label false b)).testBit 19=b ∧
    ∀i : Fin 19,(word (label false b)).testBit i.val=(word 3).testBit i.val := by
  decide +kernel

theorem cycle : ∀odd b,(link 11 (label odd b)).ok=true ∧
    (link 11 (label odd b)).next=label (!odd) b ∧
    (link 11 (label odd b)).lamp=(!b) ∧
    (word (label odd b)).testBit 14≠(word (label (!odd) b)).testBit 14 := by
  decide +kernel

def stock : Nat → List Nat
  | 0 => []
  | n+1 => cmd 11++stock n

theorem length (n : Nat) : (stock n).length=3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stock,List.length_append,ih,show (cmd 11).length=3 by decide]
    omega

def Flow (x : Row) (n : Nat) (odd b : Bool) := Held x (stock n) 20 (word (label odd b))
def Ready (x : Row) (odd b : Bool) := ∀n,Flow x n odd b
def Mark (x : Row) (n : Nat) := Tape x (stock n) ∧ Has x 0 19 (word 3)

variable {x : Row} {odd b : Bool} {n : Nat}

theorem Flow.next (h : Flow x (n+1) odd b) : Flow (stepBy x 1) n (!odd) b := by
  have a := (arc (ys:=stock n) h (cycle odd b).1).1
  rw [(cycle odd b).2.1] at a
  exact a

theorem Flow.even (k : Nat) (h : Flow x (2*k+n) odd b) :
    Flow (stepBy x (2*k)) n odd b := by
  induction k generalizing x with
  | zero => rw [stepBy_zero];simpa using h
  | succ k ih =>
    rw [show 2*(k+1)+n=2*k+n+1+1 by omega] at h
    rw [show 2*(k+1)=1+1+2*k by omega,stepBy_add,stepBy_add]
    exact ih (by simpa only [Bool.not_not] using h.next.next)

theorem Flow.payload (h : Flow x n false b) : x 19=b := by
  exact (h.data 19 (by decide)).symm.trans (encoding b).2.1

theorem Flow.mark (h : Flow x n false b) : Mark x n := by
  refine ⟨h.tape,fun i hi => ?_⟩
  rw [←(encoding b).2.2 ⟨i,hi⟩]
  exact h.data i (by omega)

theorem Mark.flow (h : Mark x n) : Flow x n false (x 19) := by
  refine ⟨h.1,fun i hi => ?_⟩
  by_cases e : i<19
  · exact ((encoding _).2.2 ⟨i,e⟩).trans (h.2 _ e)
  rw [show i=19 by omega]
  exact (encoding _).2.1

theorem Mark.discrepancy (h : Mark x (n+1)) : x 14≠stepBy x 1 14 := by
  have a := h.flow.data 14 (by decide)
  have c := h.flow.next.data 14 (by decide)
  exact fun e => (cycle false (x 19)).2.2.2 (a.trans (e.trans c.symm))

theorem Ready.next (h : Ready x odd b) : Ready (stepBy x 1) (!odd) b :=
  fun n => (h (n+1)).next

theorem Ready.even (h : Ready x odd b) (k : Nat) : Ready (stepBy x (2*k)) odd b :=
  fun n => Flow.even k (h (2*k+n))

theorem Ready.later (h : Ready x odd b) (k : Nat) : ∃p,Ready (stepBy x k) p b := by
  induction k with
  | zero => rw [stepBy_zero];exact ⟨_,h⟩
  | succ k ih =>
    obtain ⟨p,a⟩ := ih
    rw [stepBy_add]
    exact ⟨_,a.next⟩

theorem Ready.west (h : Ready x odd b) (i : Int) (l : i<0) : x i=stepBy x 1 i := by
  have w : -↑(19*(stock (-i).toNat).length : Nat) ≤ i := by rw [length];omega
  exact ((h _).tape _ w l).trans ((h.next _).tape _ w l).symm

theorem place (x : Row) (n : Nat) :
    stepBy x n=shift (run x (39*n)) (18*(n:Int)) := by
  funext i
  rw [stepBy,Recurrent.frame,shift]
  exact East.sameSite (by omega) (by omega)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Beacon
