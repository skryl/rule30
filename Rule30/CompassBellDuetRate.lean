import Rule30.CompassBellDuetEnd

/-!
During each append operation the auxiliary cursor advances at
every strobe. The head cursor moves on an initial portion of each
fixed cycle and waits for the rest. Only the slot, the fresh flag
and the individual appended bit select the portion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Duet
open Plan (Target)
open HeadPilot (q live)
open Pulse (Word)

variable {p : Target} {z k d m t : Nat} {x y : Row}

def width (z : Nat) := 64*cap z*63

def Slot.speed (a : Slot p) (z : Nat) (fresh b : Bool) :=
  let h := charge a.odd a.mark b
  64*(63*top z-h)-(if fresh then 0 else h+13)

theorem wide (z : Nat) : 0<width z := by
  have := limit z
  rw [width];omega

theorem ratio (a : Slot p) (z : Nat) (fresh b : Bool) :
    0<a.speed z fresh b ∧ a.speed z fresh b<width z := by
  have lim := limit z
  have pos := tall z
  have chargeBound : 1≤charge a.odd a.mark b ∧ charge a.odd a.mark b≤25 := by
    cases a.odd <;> cases a.mark <;> cases b <;> decide
  rw [Slot.speed,width]
  split <;> omega

theorem scale (k : Nat) (h : 0<k) : unit k=unit (k-1)*64 := by
  simpa [Nat.sub_add_cancel h] using stepUnit (k-1)

theorem period (z k : Nat) (h : 0<k) :
    unit k*cap z*63=unit (k-1)*width z := by
  rw [scale k h,width]
  ac_rfl

theorem single (p : Target) (z k : Nat) (b : Bool) :
    rise p z k [b]=63*top z-charge (odd k) (armed p k) b := by
  have a : charge (odd k) (armed p k) b≤25 := by
    cases odd k <;> cases armed p k <;> cases b <;> decide
  rw [rise,body,body,digit,cost,delta,List.head?_nil,preview,top]
  omega

theorem speed (p : Target) (z k : Nat) (h : 0<k) (fresh b : Bool) :
    gain p z k fresh [b]=unit (k-1)*(slot p k).speed z fresh b := by
  cases fresh with
  | false =>
    rw [gain,if_neg (by decide),count,single,adjust,List.head?_cons,preview]
    rfl
  | true =>
    rw [gain,if_pos rfl,scale k h,Nat.mul_assoc,single]
    rfl

/-- A finite cycle repeated until the other cursor's stop event.
The time parameter records the common duration. The observer does
not compute it or count the cycles. -/
inductive Cadence (d m : Nat) : Nat → Row → Row → Prop
  | stop {x} : Cadence d m 0 x x
  | cycle {x y t} : Cadence d m t (q.after x m) y → Cadence d m (d+t) x y

theorem Cadence.span (a : Cadence d m t x y) :
    ∃ n, t=n*d ∧ y=q.after x (n*m) := by
  induction a with
  | stop => exact ⟨0,by simp [q.origin]⟩
  | cycle _ ih =>
    obtain ⟨n,rfl,rfl⟩ := ih
    exact ⟨n+1,by rw [Nat.succ_mul,Nat.add_comm],by rw [Nat.succ_mul,Nat.add_comm,q.plus]⟩

theorem Cadence.take (d m n : Nat) (x : Row) :
    Cadence d m (n*d) x (q.after x (n*m)) := by
  induction n generalizing x with
  | zero => rw [Nat.zero_mul,Nat.zero_mul,q.origin];exact .stop
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm _ d,Nat.add_comm _ m,q.plus]
    exact .cycle (ih _)

theorem Cadence.exact (h : 0<d) (n : Nat) :
    Cadence d m (n*d) x y ↔ y=q.after x (n*m) := by
  constructor
  · intro a
    obtain ⟨i,e,g⟩ := a.span
    rwa [Nat.mul_right_cancel h e]
  rintro rfl
  exact .take _ _ _ _

def Shift (a : Slot p) (z : Nat) (fresh b : Bool) (x e y f : Row) :=
  ∃ t, roll e 6 t ∧ Cadence (width z) (a.speed z fresh b) t x y ∧ f=q.after e t

theorem shift (p : Target) (z k : Nat) (h : 0<k) (fresh b : Bool) (x y f : Row) :
    Shift (slot p k) z fresh b x (signal z k) y f ↔
      y=q.after x (gain p z k fresh [b]) ∧ f=signal z (k+1) := by
  simp only [Shift,six,exists_eq_left,moved]
  rw [period _ _ h,Cadence.exact (wide z),speed _ _ _ h]

end Rule30.Rotor.Front.Pair.Compass.Bell.Duet
