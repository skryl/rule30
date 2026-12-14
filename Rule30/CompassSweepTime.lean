import Rule30.CompassSweepRestore

/-!
The return trip uses precisely the time spent reaching the next
stage. This follows from the Chime.phase increments on a block starting
at a multiple of 2^(j+1).
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (index)
open Chime (total middle fast)
open Ruler (frame)

theorem multiples (j k : Nat) :
    2*total (2^j*k)=2^j*(j*k+2*total k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Chime.even,Nat.succ_mul j k,
      Nat.mul_assoc 2 (2^j),show j*k+k+2*total k=k+(j*k+2*total k) by omega,
      Nat.mul_add (2^j),←ih]

theorem full (j k : Nat) :
    Chime.phase (2^j*k)=2^j*(k+16*(j*k+2*total k))+1 := by
  rw [Chime.phase,show 32*total (2^j*k)=16*(2*total (2^j*k)) by omega,
    multiples,Nat.mul_left_comm 16,Nat.mul_add (2^j) k]
  omega

theorem back {j n : Nat} (h : 2^(j+1) ∣ n) :
    Chime.phase (n+2^j)=Chime.phase n+middle j := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ,full,full,Chime.even,Chime.odd,
    Nat.mul_succ,middle,Nat.mul_comm _ (2^j),Nat.add_right_comm _ 1 (2^j*(33+16*j)),←Nat.mul_add]
  apply congrArg (fun x => 2^j*x+1)
  omega

abbrev Panel := Chime.Panel

namespace Panel
variable (q : Panel)

def time (n : Nat) := q.P*(Chime.phase (step n)-Chime.phase n)
def delay (j : Nat) := q.P*middle j
def last (j : Nat) := q.P*fast j

theorem future (n : Nat) : Chime.phase n<Chime.phase (step n) := by
  have u := progress n
  have := Chime.monotone (Nat.le_of_lt u)
  omega

theorem done (n : Nat) : frame (q.row n) (q.time n)=q.row (step n) :=
  q.continuous (Nat.le_of_lt (future n))

theorem enter {n j : Nat} (h : j=index n) :
    frame (q.row n) (q.delay j)=q.row (n+2^j) := by
  rw [delay,Chime.Panel.row,Chime.Panel.row,q.offset,Chime.twice h]

theorem outside {n j : Nat} (h : j=index n) (s : j=target n) : q.time n=q.last j := by
  rw [time,ends h s,Chime.simple h,Nat.add_sub_cancel_left];rfl

theorem inside {n j : Nat} (h : j=index n) (p : j<target n) :
    q.time n=q.delay j+q.time (n+2^j)+q.delay j := by
  have v := future (n+2^j)
  rw [time,time,delay,restore h p,back (divisible h),←Nat.mul_add,←Nat.mul_add]
  rw [Chime.twice h] at v ⊢
  apply congrArg (fun d => q.P*d)
  omega

theorem fastBound (j : Nat) : 0<q.last j ∧ q.last j≤q.delay j :=
  ⟨Nat.mul_pos (q.e.positive q.i) (Chime.order j).1,Nat.mul_le_mul_left _ (Chime.order j).2.1⟩

theorem bound {n j : Nat} (h : j=index n) : q.last j≤q.time n := by
  by_cases p : j=target n
  · rw [q.outside h p];exact Nat.le_refl _
  have := begins n
  rw [q.inside h (by omega)]
  have := (q.fastBound j).2
  omega

end Panel
end Rule30.Rotor.Front.Pair.Compass.Sweep
