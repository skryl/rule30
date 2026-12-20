import Rule30.GridRevisitVisitLogicTrial

/-!
Ordinary spacetime coordinates for the two-stage handoff. The unedited
program generates a zero contact, a data-dependent latch and a third-digit
answer. The two causal tests each restart at just one changed site.
-/
namespace Rule30.Grid.Revisit.Visit.Logic
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}

def point (n t r : Nat) : Int := ↑t-↑(n+r:Nat)
def bit (u : Row) (n t r : Nat) := Rule30.run u t (point n t r)
def trial (u : Row) (n t r : Nat) := Rec.trial u t (point n t r) (!bit u n t r)

theorem value (x : Tape) (n t r : Nat) : bit (row x) n t r=steps x t (n+r) :=
  congrFun (cells_eq x t n) r

theorem runTrial (x : Tape) (n t k r d : Nat) :
    Rule30.run (trial (row x) n (t+k) r) d (point n (t+k+d) 5)=
      steps (edit (steps x t) n k r) d (n+5) := by
  have e := Rec.placed x (n+r) (t+k) (!bit (row x) n (t+k) r)
    (t+k+d) (n+5) (by omega)
  rw [show t+k+d-(t+k)=d by omega,Rec.edited,run_eq,run_eq,value,steps_add] at e
  rw [trial,value,steps_add]
  exact e.symm

theorem terminal (i a : Nat) (q : Phase4) (b : Bool) :
    Both (steps (input i a q b) (time i)) (port i) 0 q b (a+17+i) := by
  have h := pair i a q b (Nat.le_refl i)
  rwa [Nat.sub_self] at h

theorem zero (i a : Nat) (q : Phase4) (b : Bool) (l : j≤i) :
    bit (row (input i a q b)) (port i) (time j+6) 1=(i==j) := by
  have h := pair i a q b l
  rw [value,steps_add,h.1.contact h.low.opened]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem pin (i a : Nat) (q : Phase4) (b : Bool) :
    bit (row (input i a q b)) (port i) (time i+12) 4=
      (b ^^ ((phase q (a+17+i)).val==1)) := by
  rw [value,steps_add]
  exact latch (terminal _ _ _ _)

theorem answer (i a : Nat) (q : Phase4) (b : Bool) :
    bit (row (input i a q b)) (port i) (time i+14) 5=
      applyMask (mask q b) (a+17+i) := by
  rw [value,steps_add]
  exact digit (terminal _ _ _ _)

theorem editZero (i a : Nat) (q : Phase4) (b : Bool) :
    let u := row (input i a q b)
    Rule30.run (trial u (port i) (time i+6) 1) 8 (point (port i) (time i+14) 5)=
      (!bit u (port i) (time i+14) 5) := by
  dsimp only
  rw [runTrial,value,steps_add]
  exact contact (by unfold port;omega) (terminal _ _ _ _)

theorem editLatch (i a : Nat) (q : Phase4) (b : Bool) :
    let u := row (input i a q b)
    Rule30.run (trial u (port i) (time i+12) 4) 2 (point (port i) (time i+14) 5)=
      (!bit u (port i) (time i+14) 5) := by
  dsimp only
  rw [runTrial,value,steps_add]
  exact write (by unfold port;omega) (terminal _ _ _ _)

theorem retained (i a : Nat) (q : Phase4) (b : Bool) (d : Nat) :
    decode q b (lead 14) (cells (input i a q b) (time i+14) (port i)) d=(a+17+i)%2^d := by
  rw [cells_eq,steps_add]
  exact stored (terminal _ _ _ _) _

end Rule30.Grid.Revisit.Visit.Logic
