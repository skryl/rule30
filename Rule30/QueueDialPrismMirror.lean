import Rule30.QueueDialTintResult

/-! A finite-speed external delay. Both outbound markers start at the
stationary endpoint. The slow marker moves on ticks 1,4,7,... from
its emission. The chase moves at every tick, reflects at first contact
and returns at full speed. Ages at the endpoint are in pairs of
ordinary ticks. The separation is not bounded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 400000

def tick (s : Nat) := 1+2*s

def slow (t : Nat) := (t+2)/3

theorem advance (t : Nat) :
    slow (t+1)=slow t + (if t%3=0 then 1 else 0) := by
  unfold slow;split <;> omega

def contact (e b d : Nat) :=
  slow (tick b+d-tick e)=d ∧ ∀k<d,k<slow (tick b+k-tick e)

theorem caught (e b d : Nat) (h : e≤b) :
    contact e b d ↔ d=b-e := by
  unfold contact slow tick
  constructor
  · rintro ⟨a,f⟩
    by_cases g : b-e<d
    · have := f _ g;omega
    omega
  rintro rfl
  exact ⟨by omega,fun k l => by omega⟩

def mirror (e b s : Nat) :=
  e≤b ∧ ∃d,contact e b d ∧ tick s=tick b+d+d

theorem returned (e b s : Nat) (h : e≤b) :
    mirror e b s ↔ s+e=2*b := by
  unfold mirror tick
  constructor
  · rintro ⟨_,d,a,f⟩
    have := (caught _ _ _ h).mp a
    omega
  exact fun g => ⟨h,_,(caught _ _ _ h).mpr rfl,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
