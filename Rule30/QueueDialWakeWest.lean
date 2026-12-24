import Rule30.QueueDialWakeCap

/-! The carry follows a westbound diagonal through the periodic
half-line. At each ordinary tick an adjacent pair receives one bit
from the preceding pair and emits one bit for the next. The pulse
through any chosen side means return of that entire moving suffix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
open Ruler (frame)
local notation "unitClock" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def field (s : Nat) := (unitClock p w).row s

def localBit (s m : Nat) := Skate.probe (field p w s) m

def carry (s m : Nat) :=
  start p w s && fold (field p w s) (unitClock p w).x (-1) (fun i => i/2) m

theorem physical (s m : Nat) :
    localBit p w s m=
      (run ((Bearing.code p).row w) (1+s+m/2)
        (↑(1+s:Nat)-1-↑(m/2:Nat)-↑(m%2:Nat)) != Skate.phase (m/2) (m%2)) := by
  rw [localBit,field,←Gauge.member,Gauge.physical,Skate.world]

theorem stage (s m : Nat) :
    carry p w s (m+1)=(carry p w s m && !localBit p w s m) := by
  have f : frame (unitClock p w).x (m/2) (-1-↑m)=
      frame Gauge.rail (m/2) (-1-↑m) := by
    apply Pulse.cone
    exact fun i l u => Gauge.fixed p w i (by omega)
  rw [carry,carry,fold,f,localBit,Skate.compare,Bool.and_assoc]
  rw [show ∀a b : Bool, (!(a != b))=(a==b) by decide]

theorem pair (s z : Nat) :
    carry p w s (2*(z+1))=
      (carry p w s (2*z) && !localBit p w s (2*z) && !localBit p w s (2*z+1)) := by
  rw [show 2*(z+1)=2*z+1+1 by omega,stage,stage]

theorem correct (s m : Nat) (l : size p w≤s) :
    carry p w s m=true ↔ east (field p w s) (unitClock p w).x (-↑m) := by
  let q := unitClock p w
  rw [carry,Bool.and_eq_true,opened p w s l]
  have k : (-1:Int)-↑m+1= -↑m := by omega
  constructor
  · rintro ⟨h,u⟩
    have a : east (field p w s) q.x (-1+1) := by rw [show (-1:Int)+1=0 by omega];exact h
    rw [sampled a,k] at u
    exact u
  intro h
  have f : east (field p w s) q.x 0 := fun i r => h i (by omega)
  have a : east (field p w s) q.x (-1+1) := by rw [show (-1:Int)+1=0 by omega];exact f
  exact ⟨f,by rw [sampled a,k];exact h⟩

theorem guard (s m : Nat) (l : size p w≤s) :
    carry p w s m=true ↔ Cursor.agrees (unitClock p w).d (-↑m)
      ((unitClock p w).row s) (unitClock p w).x := by
  let q := unitClock p w
  rw [correct p w s m l]
  constructor
  · exact fun f i g _ => f i g
  intro h i e
  by_cases k : i≤q.d
  · exact h i e k
  exact q.fixed s i (by omega)

theorem atTap (s m j : Nat) (l : size p w≤s)
    (a : -↑m=(unitClock p w).tap j) :
    carry p w s m=true ↔ 2^(j+1) ∣ s := by
  let q := unitClock p w
  rw [guard p w s m l,a]
  have h := Cursor.exactBand q 0 s j
  rw [Nat.zero_add,q.zero] at h
  exact h

theorem entry (n : Nat) : size p w≤Gauge.age p w n := by
  apply Nat.le_trans (fits p w)
  have k : Gauge.scale p w≤2^Gauge.rank p w n :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  rw [seedTime,Nat.mul_comm,Gauge.age,Gong.release]
  exact Nat.mul_le_mul k (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
