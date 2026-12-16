import Rule30.TrackFlagClock

/-! Run the complete TrackBeacon command protocol after a finite startup
on the physical receiver orbit. The external observer still authenticates
the visits. No register state or source cell is supplied after tick zero. -/
namespace Rule30.TrackFlag.Mount
open TrackBeacon
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable (a : Mount) (P w : Word)

def start := a.stride*age a.device 0 P (Weave.input w)
def arrival (k : Nat) := a.stride*age a.device k P (queue P w k)

/-- The offset from the initial observation is the reader's own elapsed
time. The absolute date is measured on the stationary receiver orbit. -/
def Open (k t : Nat) :=
  ∃d Q n, Visit a.device (board a.device P w) k d Q n ∧ t=a.start P w+d

def contact (k t : Nat) : Int := ↑t+pin a.device k 0

def Stop (t : Nat) :=
  ∃k,a.Open P w k t ∧ run a.x t (a.contact k t)=false

theorem startup : frame a.x (a.start P w)=board a.device P w := rfl

variable {a P w} {k t : Nat}

theorem opens : a.Open P w k t ↔ Valid P w k ∧ t=a.arrival P w k := by
  constructor
  · rintro ⟨d,Q,n,v,rfl⟩
    exact ⟨(launch v).1,(launch v).2.2.2.2⟩
  rintro ⟨g,rfl⟩
  obtain ⟨d,n,v⟩ := reaches (q:=a.device) g
  exact ⟨d,P,n,v,(launch v).2.2.2.2.symm⟩

theorem movie (v : a.Open P w k t) :
    frame a.x t=a.device.row (age a.device k P (queue P w k)) := by
  rw [(opens.mp v).2]
  rfl

theorem generated (v : a.Open P w k t) :
    head a.device (frame a.x t) k=tip (queue P w k) := by
  rw [movie v,bit _ _ _ _ (guarded ..)]

theorem low (v : a.Open P w k t) :
    run a.x t (a.contact k t)=false ↔ Last P w k := by
  have e : run a.x t (a.contact k t)=frame a.x t (pin a.device k 0) := by
    rw [contact,frame,Int.add_comm]
  rw [e,movie v,←Bool.not_eq_true,alive,Classical.not_not]
  exact ⟨fun l => ⟨(opens.mp v).1,l⟩,fun h => h.2⟩

theorem source (a : Mount) (P w : Word) :
    (∃t,a.Stop P w t) ↔ Halts CTS.next CTS.halted (CTS.initial (Track.Shape.table P) (Weave.input w)) := by
  rw [stops]
  constructor
  · rintro ⟨t,k,v,e⟩
    exact ⟨k,(low v).mp e⟩
  rintro ⟨k,h⟩
  have v : a.Open P w k (a.arrival P w k) := opens.mpr ⟨h.1,rfl⟩
  exact ⟨_,k,v,(low v).mpr h⟩

theorem earliest (v : a.Open P w k t) :
    a.stride*2^(3*k)*16385≤t := by
  have e := limits a.device k
  rw [(opens.mp v).2,arrival,age,←Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A launch is far east of the stationary detector, even for rank zero. -/
theorem far (v : a.Open P w k t) : 8192≤a.contact k t ∧ 8192*(a.contact k t)≥8190*(t:Int) := by
  have f := earliest v
  have l := a.lower (3*k+1)
  have w := a.width
  have d := Nat.le_mul_of_pos_right a.stride (Nat.two_pow_pos (3*k))
  have z := Nat.two_pow_pos (3*k)
  rw [Nat.pow_succ,←Nat.mul_assoc] at l
  simp only [contact,pin,Nat.add_zero]
  omega

theorem wait (v : a.Open P w k t) :
    ∃n,t=1048576*n ∧ n%2=0 ∧ run a.x t 18=false := by
  let u := age a.device k P (queue P w k)
  have e : t=1048576*(2*(Schedule.period a.q*u)) := by
    rw [(opens.mp v).2,arrival,stride,Schedule.round]
    unfold u
    ac_rfl
  exact ⟨_,e,by omega,by rw [e,(Schedule.station a.armed _).1,decide_eq_false (by omega)]⟩

end Rule30.TrackFlag.Mount
