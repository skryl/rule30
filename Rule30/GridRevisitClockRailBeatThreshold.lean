import Rule30.GridRevisitClockRailBeatGate

/-!
An all-time three-tick threshold alarm for arbitrary legal parity
programs. One extra instruction shifts only even thresholds.
The receiver is the same site for every threshold, program and input.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat.Gate
open HiddenTile (Strip)
open HiddenTile.Restart (Past Bar under realized)
open Ruler (frame)
open Switch (blank field)
set_option Elab.async false
set_option maxHeartbeats 3400000

variable {y : Row} {t r : Nat} {i : Int}
open Meter (load align date base result)
open Parity (Op Safe)
variable {a : Bool} {v : List Op} {z : Nat}

def adjust (v : List Op) (z : Nat) := v++[if z%2=0 then Op.inc else Op.hold]
def cutoff (v : List Op) (z : Nat) := base (align (adjust v z))+60*(z/2)+4
def input (v : List Op) (a : Bool) (z : Nat) := close (cutoff v z) (load (adjust v z) a)
def deadline (v : List Op) (a : Bool) (z : Nat) := Meter.date (align (adjust v z)) a
def alarm (x : Row) := ∃t,sees x t

theorem safe (h : Safe a.toNat v) (z : Nat) : Safe a.toNat (adjust v z) := by
  rw [adjust,Parity.safe_append]
  exact ⟨h,by split <;> exact ⟨trivial,trivial⟩⟩

theorem shifted (v : List Op) (a : Bool) (z : Nat) :
    result (adjust v z) a=result v a+(if z%2=0 then 1 else 0) := by
  rw [result,adjust,Parity.value_append]
  split <;> rfl

theorem classify (v : List Op) (a : Bool) (z : Nat) :
    (result v a≤z → deadline v a z+2≤cutoff v z) ∧
    (z<result v a → cutoff v z<deadline v a z) := by
  rw [deadline,Meter.date,Meter.unchanged,shifted,cutoff]
  split <;> constructor <;> intro <;> omega

theorem phase (v : List Op) (z : Nat) : cutoff v z%12=0 := by
  have := (Meter.length (adjust v z)).1
  unfold cutoff base Meter.delay;omega

theorem accepted (h : Safe a.toNat v) (g : result v a≤z) :
    Meter.First (input v a z) (deadline v a z) := by
  exact pass (Meter.first (Meter.safety (safe h z))) ((classify v a z).1 g)

theorem refused (h : Safe a.toNat v) (g : z<result v a) :
    Quiet (load (adjust v z) a) (cutoff v z) := by
  refine ⟨fun j l => (Meter.common (safe h z) j l).trans (Switch.shared j l).symm,?_,?_⟩
  · intro t l
    have := (classify v a z).2 g
    unfold deadline at this
    exact Meter.rhythm (safe h z) (by omega)
  rw [normal,show (8+cutoff v z)%12=8 by have := phase v z;omega]
  decide

theorem threshold (h : Safe a.toNat v) (z : Nat) :
    alarm (input v a z) ↔ result v a≤z := by
  constructor
  · rintro ⟨t,g⟩
    exact Nat.le_of_not_gt (fun e => (refused h e).never t g)
  intro e
  exact ⟨_,(accepted h e).1⟩

theorem zero (h : Safe a.toNat v) : alarm (input v a 0) ↔ result v a=0 := by
  rw [threshold h,Nat.le_zero]

theorem rejected (h : Safe a.toNat v) (g : z<result v a) (l : cutoff v z≤t) :
    Rule30.run (input v a z) t 0=true := (refused h g).fixed l

theorem east (v : List Op) (a : Bool) (z : Nat) (j : Int)
    (l : ↑(Meter.offset (align (adjust v z)))-2<j) : input v a z j=false := by
  have d : 4≤cutoff v z := by unfold cutoff;omega
  rw [input,close,if_neg (by omega),load]
  exact Meter.east _ _ _ l

theorem same (v : List Op) (a b : Bool) (z : Nat) (j : Int)
    (l : j≠↑(Meter.offset (align (adjust v z)))-2) : input v a z j=input v b z j := by
  rw [input,input,close,close,load,load,Meter.same _ a b _ l]

end Rule30.Grid.Revisit.ClockRail.Beat.Gate
