import Rule30.DoubleTapeProbeAlter
import Rule30.TwoFiveJoint

/-! One stationary detector listens to the same low digit that
drives the retained high bit. The chosen visit is independent of
the eastern marker. One initial marker edit or one later digit
edit reverses the detector decision. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Sensor
open Ruler Two.Feedback
open Five.Joint (accept accepted)
set_option Elab.async false

def phase (m : Nat) : Digit := ⟨(m+1)%4,by omega⟩
def raw (m n : Nat) := source (phase m) m n accept
def board (m n : Nat) := place (raw m n) m accept
def altered (m n : Nat) := physicalEdit (raw m n) m accept
def front (m n t : Nat) : Row := fun j =>
  run (board m n) t (j+↑t+site m accept)
def flag (m : Nat) (b : Bool) :=
  join (phase m) m accept (Distance.switch false m (fun _ => false) b)
def switched (m : Nat) (b : Bool) := place (flag m b) m accept

variable {x : Row} {m n i : Nat}

theorem phase.start (m : Nat) : sub (phase m) m=1 := by
  apply Fin.ext
  change ((m+1)%4+3*m)%4=1
  omega

theorem phase.output (m n : Nat) :
    lowOut (phase m) m n=if m=n then 1 else 0 := by
  rw [lowOut,phase.start]
  by_cases a : m=n <;> simp only [a,decide_true,decide_false,if_true,if_false] <;> rfl

theorem Loaded.decisions (h : Loaded x (phase m) m n accept) (le : m≤n) :
    (∀ t, Five.detector.fires (run (place x m accept) t) ↔
      t=date m accept ∧ m<n) ∧
    (∀ t, Five.detector.fires (run (physicalEdit x m accept) t) ↔
      tick m+t=date m accept ∧ m=n) := by
  constructor
  · intro t
    rw [h.pulse le,accepted,bitOut,decide_eq_true_eq,phase.output]
    exact and_congr Iff.rfl (by split <;> simp <;> omega)
  intro t
  rw [h.edited le,accepted,opposite,decide_eq_true_eq,phase.output]
  exact and_congr Iff.rfl (by split <;> simp <;> omega)

theorem front.eq (m n t : Nat) : front m n t=frame (raw m n) t :=
  funext (physical (raw m n) m accept t)

theorem board.register (m : Nat) (le : i≤n) :
    let x := front m n (duration i)
    let a := amount (phase m) (top (phase m) m accept)
    Bank.read x=(a+7*i)%8 ∧ frame x 11 0=decide (i=n) ∧
    value (frame x 16)=(value x+if i=n then 0 else 3)%4 ∧
    wire (frame x 16)=decide (value (frame x 16)=0) := by
  have h := (source.loaded (phase m) m n accept).ready.program le
  rw [front.eq]
  simpa only [delta,Bool.xor_false,Bool.false_eq_true,if_false] using h

theorem board.shared (le : m≤n) :
    let x := board m n
    let y := altered m n
    let u := tick m
    let j := address m accept
    let later := duration (m+1)
    let high := -10+↑later+site m accept
    value (front m n u)=(decide (m=n)).toNat ∧
    (∀ k, y k≠run x u k ↔ k=j) ∧
    (∀ t, Five.detector.fires (run x t) ↔ t=date m accept ∧ m<n) ∧
    (∀ t, Five.detector.fires (run y t) ↔ u+t=date m accept ∧ m=n) ∧
    (m<n → run y 64624 high≠run x later high) := by
  have h : Loaded (raw m n) (phase m) m n accept := source.loaded ..
  have a := h.decisions le
  refine ⟨?_,physicalEdit.single (raw m n) m accept,a.1,a.2,fun lt => (h.causal lt).mpr ?_⟩
  · rw [front.eq,(h.signal le).1,phase.output]
    by_cases z : m=n <;> simp [z]
  rw [phase.output,if_neg (by omega)]
  decide

theorem flag.loaded (m : Nat) (b : Bool) :
    Loaded (flag m b) (phase m) m (Distance.amount m b) accept :=
  join.loaded _ _ _ (Distance.switch.ready ..).1

theorem switched.single (m : Nat) (j : Int) :
    switched m false j≠switched m true j ↔ j=Distance.index m+site m accept := by
  rw [switched,switched,place,place,Five.FromRay.position,Five.FromRay.position,
    ←show site m accept=Five.FromRay.distance (-9) (test m) accept by rfl,flag,flag,join,join]
  split
  · unfold Distance.index
    simp;omega
  rw [Distance.switch.single]
  omega

theorem switched.alarm (m : Nat) (b : Bool) (t : Nat) :
    Five.detector.fires (run (switched m b) t) ↔ t=date m accept ∧ b=false := by
  have a : m≤Distance.amount m b := by cases b <;> simp [Distance.amount]
  rw [switched,((flag.loaded m b).decisions a).1]
  exact and_congr Iff.rfl (by cases b <;> simp [Distance.amount])

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Sensor
