import Rule30.CompassTurnOptions

/-!
The acceptance test reads actual Rule 30 sites at two offsets
before either candidate boundary. The durations are measured
from the mounted command entry. There is no edit or external
instruction between entries.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn.Panel
open Gray (Words state index)
open Ruler (frame)
open Tally (Board)

variable (q : Panel)

def installed (n : Nat) := q.mount q.cap (stretch n)
def time (n t : Nat) := q.P*(t-clock n)
def value (x : Row) (n j t : Nat) :=
  let d := q.time n t
  run x d (q.tag j-q.r+↑d)
def reject (x : Row) (n j p : Nat) :=
  q.value x n j (q.before n j p) ^^ q.value x n j (q.after n j p)
def accept (x : Row) (n j : Nat) :=
  Odometer.first (fun p => !(q.reject x n j p)) 1
def cost (x : Row) (n : Nat) :=
  let j := index n
  q.time n (clock (trial n j (q.accept x n j)))

theorem atTime {n t : Nat} (h : clock n≤t) :
    frame (q.installed n) (q.time n t)=PhaseReader.atSite (q.stream t) q.r := by
  rw [installed,q.moved]
  exact congrArg (fun y => PhaseReader.atSite y q.r) (q.continuous h)

theorem measure {n t : Nat} (h : clock n≤t) (j : Nat) :
    q.value (q.installed n) n j t=q.stream t (q.tag j) := by
  change frame (q.installed n) (q.time n t) (q.tag j-q.r)=_
  rw [q.atTime h,PhaseReader.atSite,show q.r+(q.tag j-q.r)=q.tag j by omega]

theorem check {n j : Nat} (h : j=index n) (p : Nat) :
    q.reject (q.installed n) n j p=q.signal n j p := by
  obtain ⟨a,b,_⟩ := q.timely h p
  rw [reject,q.measure (Nat.le_of_lt a),q.measure (Nat.le_of_lt (Nat.lt_trans a b))]
  rfl

theorem choice {n j : Nat} (h : j=index n) :
    q.accept (q.installed n) n j=(branch n j).toNat := by
  obtain ⟨a,_,b,c⟩ := q.first h
  apply Tally.found a
  · rw [q.check h,b];rfl
  intro p hp
  rw [q.check h,c _ hp];rfl

theorem observed {n j : Nat} (h : j=index n) :
    let x := q.installed n
    q.reject x n j 0=(!(state n).record j && !(state n).record (j+1)) ∧
      q.accept x n j=(branch n j).toNat ∧
      q.cost x n=q.opening (step n)-q.opening n := by
  dsimp only
  refine ⟨?_,q.choice h,?_⟩
  · rw [q.check h,q.gate h,←inputs h];rfl
  simp only [cost,q.choice rfl,step,time,opening,Nat.mul_sub]

theorem transition (n : Nat) :
    let t := q.cost (q.installed n) n
    0<t ∧ frame (q.installed n) t=q.installed (step n) := by
  have a := progress n
  have g := q.earlier (Nat.le_of_lt a)
  dsimp only
  rw [(q.observed (rfl : index n=_)).2.2]
  refine ⟨by omega,?_⟩
  rw [installed,q.moved]
  exact congrArg (fun y => PhaseReader.atSite y q.r) (q.movement (Nat.le_of_lt a))

end Rule30.Rotor.Front.Pair.Compass.Turn.Panel
