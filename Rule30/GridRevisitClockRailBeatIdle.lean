import Rule30.GridRevisitClockRailBeatRead
import Rule30.Locality

/-!
An unbroken periodic board for the 12-tick alarm. It agrees with
every aligned meter on the whole western half-line. In particular
a 101 at site zero never comes from the idle field.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat.Switch
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}
variable {a c : Bool} {m : Nat}

def word (t : Nat) : Nat :=
  match t%12 with
  | 0 => 0xc3e527abb3c80f5
  | 1 => 0x261dfc2a2e3c185
  | 2 => 0xfd31026b696234d
  | 3 => 0x01eb87ca4f57679
  | 4 => 0x830a4c3bf8545c7
  | 5 => 0x469bfa6204d6d2c
  | 6 => 0xecf203d70f949ea
  | 7 => 0x8b8f06149877f0a
  | 8 => 0xda588d37f4c409a
  | 9 => 0x93d5d9e407ae1f2
  | 10 => 0xfe15171e0c2930e
  | _ => 0x8135b4b11a6fe98

def field (t : Nat) : Row := fun j => (word t).testBit ((24-j)%60).toNat
def blank := field 0

theorem cycle (t : Nat) : word (t%12)=word t := by simp [word]

theorem update (t : Nat) : Rule30.step (field t)=field (t+1) := by
  have q : ∀u : Fin 12, ∀i : Fin 60, localRule
      ((word u.val).testBit ((i.val+1)%60))
      ((word u.val).testBit i.val)
      ((word u.val).testBit ((i.val+59)%60)) =
      (word (u.val+1)).testBit i.val := by decide +kernel
  funext j
  have z := q ⟨t%12,by omega⟩ ⟨((24-j)%60).toNat,by omega⟩
  dsimp only at z
  rw [cycle t,←cycle (t%12+1),show (t%12+1)%12=(t+1)%12 by omega,cycle] at z
  rw [Rule30.step,field,field,field,field,
    show ((24-(j-1))%60).toNat=(((24-j)%60).toNat+1)%60 by omega,
    show ((24-(j+1))%60).toNat=(((24-j)%60).toNat+59)%60 by omega]
  exact z

theorem runBlank (t : Nat) : Rule30.run blank t=field t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Rule30.run,ih,update]

theorem periodic (j : Int) : blank (j+60)=blank j := by
  rw [blank,field,field,show (24-(j+60))%60=(24-j)%60 by omega]

theorem shared (j : Int) (l : j≤0) : blank j=Meter.west j := by
  rw [blank,field,Meter.west,bar,Stage.periodic,
    show ((24-j)%60).toNat=(24+(-j).toNat)%60 by omega]
  rfl

theorem steady (t : Nat) : Rule30.run blank t 0=normal (8+t) := by
  have q : ∀u : Fin 12, (word u.val).testBit 24=normal (8+u.val) := by decide +kernel
  rw [runBlank,field,←cycle t]
  have e := q ⟨t%12,by omega⟩
  dsimp only at e
  unfold normal at *
  rwa [show (8+t)%12=(8+t%12)%12 by omega]

theorem never (t : Nat) : ¬sees blank t := by
  simp only [sees,hit]
  rw [steady,steady,steady,←Nat.add_assoc _ t 1,←Nat.add_assoc _ t 2]
  exact silent (8+t)

end Rule30.Grid.Revisit.ClockRail.Beat.Switch
