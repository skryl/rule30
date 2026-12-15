import Rule30.CompassBellDuetPop

/-!
An auxiliary cursor advances from the delayed terminal to a power
of two by a fixed number of additional records. Appending one bit
will require exactly six more strict records of this cursor.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Duet
open HeadPilot (q live)
open Plan (Target)
open Ring.Peak (level gap Link factor covers)
open Queue.Half (date links)

def top (z : Nat) := terminal z+1
def height (z : Nat) := (top z).log2+1
def cap (z : Nat) := 2^height z

theorem limit (z : Nat) : top z<cap z := Nat.lt_log2_self

theorem tall (z : Nat) : 13≤top z := by rw [top,terminal];omega

/-- Computed from the fixed payload only. -/
def remaining (H s : Nat) : Nat :=
  if s<H then remaining H (Queue.Half.tick s)+1 else 0
termination_by H-s
decreasing_by
  have h : 0<gap s := Nat.two_pow_pos _
  unfold Queue.Half.tick
  omega

def extra (z : Nat) := remaining (cap z) (top z+1)

private theorem attain (a s : Nat) (p : 0<s) (b : s≤2^a) :
    Queue.Half.clock s (remaining (2^a) s)=2^a := by
  rw [remaining]
  split
  · next small =>
    have h : gap s≤s := Nat.le_of_dvd p (covers p)
    have t : level s≤a := by
      apply Nat.le_of_not_gt
      intro g
      have y : 2^(a+1)≤gap s := Nat.pow_le_pow_right (by decide) g
      rw [Nat.pow_succ] at y
      omega
    have d : gap s∣2^a-s := Nat.dvd_sub (Nat.pow_dvd_pow 2 t) (covers p)
    have v := Nat.le_of_dvd (by omega : 0<2^a-s) d
    rw [Queue.Half.nextClock]
    exact attain a (Queue.Half.tick s) (by unfold Queue.Half.tick;omega) (by unfold Queue.Half.tick;omega)
  rw [Queue.Half.clock];omega
termination_by 2^a-s
decreasing_by
  have h : 0<gap s := Nat.two_pow_pos _
  unfold Queue.Half.tick
  omega

theorem scaleGap (k : Nat) {s : Nat} (p : 0<s) : gap (unit k*s)=unit k*gap s := by
  obtain ⟨m,h⟩ := factor p
  have e : level (unit k*s)=6*k+level s := by
    apply Gray.selected (m:=m)
    rw [Nat.sub_add_cancel (Nat.mul_pos (positive k) p),Nat.pow_add,Nat.mul_assoc]
    exact congrArg (unit k*·) h
  rw [gap,e,Nat.pow_add]
  rfl

theorem scaleClock (k n : Nat) {s : Nat} (p : 0<s) :
    Queue.Half.clock (unit k*s) n=unit k*Queue.Half.clock s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 0<Queue.Half.clock s n := by rw [←Queue.Half.elapsed];omega
    rw [Queue.Half.clock,ih,Queue.Half.tick,scaleGap k h,←Nat.mul_add]
    rfl

theorem arrive (z k : Nat) :
    Queue.Half.clock (unit k*(top z+1)) (extra z)=unit k*cap z := by
  rw [scaleClock _ _ (Nat.succ_pos _),extra,cap,attain _ _ (Nat.succ_pos _) (limit z)]

def signal (z k : Nat) := live (unit k*cap z)

def roll (x : Row) (n t : Nat) := links (Link x) n 0 t

theorem span {s : Nat} (a : 0<s) (n u : Nat) :
    roll (live s) n u ↔ s+u=Queue.Half.clock s n := by
  have h := (Queue.Half.Dial.records a).take n 0 u
  rw [Queue.Half.opening,Nat.zero_add] at h
  rw [roll,h,←Queue.Half.elapsed]
  exact Nat.add_left_cancel_iff.symm

def prepare (z : Nat) (x y : Row) :=
  ∃ t, roll x (extra z) t ∧ y=q.after x t

theorem prepared (p : Target) (z k : Nat) (y : Row) :
    prepare z (delayed p z k []) y ↔ y=signal z k := by
  have e : delayed p z k []=live (unit k*(top z+1)) := by
    rw [delayed,launch,body,top,Nat.mul_succ (unit k) (terminal z+1)]
  have pos := Nat.mul_pos (positive k) (Nat.succ_pos (top z))
  rw [prepare,e]
  constructor
  · rintro ⟨t,g,rfl⟩
    rw [Ring.advance,(span pos ..).mp g,arrive,signal]
  rintro rfl
  let s := unit k*(top z+1)
  refine ⟨date s (extra z),(span pos ..).mpr (Queue.Half.elapsed ..),?_⟩
  rw [Ring.advance,Queue.Half.elapsed,arrive,signal]

private theorem repeatPow (a n : Nat) : Queue.Half.clock (2^a) n=2^(a+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Queue.Half.clock,ih,Queue.Half.tick,Ring.Peak.Color.dyadic,←Nat.mul_two,←Nat.pow_succ]
    rfl

theorem six (z k t : Nat) :
    roll (signal z k) 6 t ↔ t=unit k*cap z*63 := by
  have e : unit k*cap z=2^(6*k+height z) := (Nat.pow_add ..).symm
  rw [signal,e,span (Nat.two_pow_pos _),repeatPow,Nat.pow_add _ _ 6]
  omega

theorem moved (z k : Nat) :
    q.after (signal z k) (unit k*cap z*63)=signal z (k+1) := by
  rw [signal,Ring.advance,signal,stepUnit]
  apply congrArg live
  rw [Nat.mul_right_comm (unit k) 64 (cap z)]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Duet
