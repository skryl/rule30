import Rule30.QueueDialPinSize

/-! Prepare part of the single-one orbit before installation. The
right frontier walks into site zero at the desired startup instant.
The row at that very tick agrees everywhere with the Pin seed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 650000

def trigger (x : Row) (t : Nat) :=
  run x t 0=true ∧ ∀s<t,run x s 0=false

def prepare (w : Word) (d : Nat) : Row :=
  fun i => frame Pin.single (body w-d) (i+↑d)

theorem translated (x : Row) (a : Int) (t : Nat) (i : Int) :
    run (fun j => x (j+a)) t i=run x t (i+a) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,show i-1+a=i+a-1 by omega,show i+1+a=i+a+1 by omega]

theorem field (w : Word) (d t : Nat) (i : Int) :
    run (prepare w d) t i=frame Pin.single (body w-d+t) (i+↑d-↑t) := by
  unfold prepare
  rw [translated,Ruler.add]
  change _=run _ t (i+↑d-↑t+↑t)
  rw [Int.sub_add_cancel]

theorem first (w : Word) (d t : Nat) : trigger (prepare w d) t ↔ t=d := by
  have atZero (s : Nat) (l : s≤d) :
      run (prepare w d) s 0=decide (s=d) := by
    rw [field,Pin.east _ _ (by omega),Pin.single]
    exact decide_eq_decide.mpr (by omega)
  constructor
  · rintro ⟨f,g⟩
    by_cases u : d<t
    · have h := g d u
      rw [atZero d (by omega),decide_eq_true rfl] at h;contradiction
    rw [atZero t (by omega)] at f;exact of_decide_eq_true f
  rintro rfl
  exact ⟨(atZero _ (by omega)).trans (decide_eq_true rfl),
    fun s h => (atZero _ (by omega)).trans (decide_eq_false (by omega))⟩

theorem opens (w : Word) (d : Nat) (h : d≤body w) :
    run (prepare w d) d=Pin.seed w := by
  funext i
  rw [field,Nat.sub_add_cancel h,Int.add_sub_cancel];rfl

theorem lone (w : Word) (i : Int) :
    prepare w (body w) i=decide (i= -↑(body w)) := by
  rw [prepare,Nat.sub_self,Ruler.origin,Pin.single]
  exact decide_eq_decide.mpr (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
