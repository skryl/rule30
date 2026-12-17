import Rule30.BobbinLoopRestart

/-!
The same spatial alarm is exact at every tick. A contact is
available every third stationary return with no intervention.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

variable {x y : Row} {n : Nat} {i : Value}

theorem observe {s : Nat} (g : Station.Ready (run x s) repeatN n i)
    (l : s≤16780) (t : Nat) :
    detector.fires (run x t) ↔
      ∃ k,t=s+anchor k ∧ state (maps repeatN) n i k=4 := by
  by_cases h : t<s
  · constructor
    · exact fun a => False.elim (beforeRestart g l h (confirmed a))
    rintro ⟨k,z,_⟩
    omega
  have a := g.spatial (t-s)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at a
  rw [a]
  exact exists_congr fun _ => and_congr_left fun _ => by omega

theorem running (n k : Nat) : state (maps repeatN) n 1 k≠4 := by
  have s : state (maps repeatN) n 0 (2+k)=state (maps repeatN) n 1 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [←Nat.add_assoc,state,ih,state]
      rfl
  rw [←s]
  exact never _ _

theorem alarm (g : Station.Ready x repeatN n 3) (b : Bool) (t : Nat) :
    detector.fires (run (choose (moment x) b) t) ↔
      b=true ∧ ∃ k,t=6488+period*k := by
  rw [observe (reset g b) (by decide)]
  cases b
  · simp [running]
  simp only [stopped,if_true,true_and,and_true,anchor]
  exact exists_congr fun _ => by omega

def home (k : Nat) := orbit Tag.base (3*k+1)
def row (k : Nat) (b : Bool) := choose (moment (home k)) b
def inputRow (b : Bool) := row 0 b

theorem holds (k : Nat) : Station.Ready (home k) repeatN (3*k+1) 3 := by
  have a := Tag.baseReady.after (3*k+1)
  rw [(Station.cycle 0 k).2.1,Nat.zero_add] at a
  exact a

theorem unassisted (k : Nat) : run (inputRow false) (period*(3*k))=row k false := by
  have eq (j : Nat) : row j false=run Tag.base (period*(3*j+1)+64014) := by
    rw [row,quiet (holds j).round,moment,home,orbit,←run_add]
  rw [inputRow,eq,eq,←run_add]
  apply congrArg (run Tag.base)
  unfold period
  omega

theorem same (k : Nat) (j : Int) : row k false j≠row k true j ↔ j=2562 := by
  simp only [row,choose,Hub.replace]
  split <;> simp_all

theorem literal (k : Nat) (b : Bool) :
    marker (row k b)=tag b ∧ active (row k b)=P := displayed (holds k).round b

theorem reports (k : Nat) (b : Bool) (t : Nat) :
    detector.fires (run (row k b) t) ↔
      b=true ∧ ∃ j,t=6488+period*j := alarm (holds k) b t

end Rule30.ForwardLoom.Bobbin.Loop
