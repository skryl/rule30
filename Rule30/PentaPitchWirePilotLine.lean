import Rule30.PentaPitchWirePilotLatch
import Rule30.PentaPitchArm

/-! An unmarked periodic train plus the actual pilot row. Only
the two gated contacts are used from the latter. -/
namespace Rule30.Penta.Pitch.Wire.Pilot
set_option Elab.async false
set_option maxRecDepth 4096


structure State where
  pilot : Clock
  train : Train.Track
  hold : Bits
  east : Nat → Fin 17 → Bool
  back : Row

def attach (p : Clock) (z : Train.State) : State :=
  ⟨p,z.train,z.hold,z.east,z.back⟩

def contacts (p : Clock) : Train.Track := fun u i =>
  if u.val=0 then pulse p i true
  else if u.val=31 then pulse p i false
  else false

def view (z : State) : Train.State :=
  ⟨z.train,contacts z.pilot,z.hold,z.east,z.back⟩

def update (L : Nat) (mask : Bits) (x : Row) (z : State) :=
  attach (move z.pilot) (Train.step L mask x (view z))

def draw {Q : Type} (c : Code Q) (x : Row) (z : State) :=
  Pitch.drive c x (view z)

theorem read0 (j t : Nat) :
    contacts (clock t) 0 (pin j)=Train.paint 0 t 0 (pin j) := by
  apply Bool.eq_iff_iff.mpr
  change pulse (clock t) (pin j) true=true ↔ _
  rw [pinPulse,Train.markerAt];rfl

theorem read31 (i : Int) (t : Nat) :
    contacts (clock t) 31 i=Train.paint 0 t 31 i := by
  apply Bool.eq_iff_iff.mpr
  change pulse (clock t) i false=true ↔ _
  rw [exactly,Train.paint,Train.lit]
  change (∃k,t=39*k+0 ∧ i=pin k) ↔
    ∃k q : Int,i= -18*k-1-18 ∧ (t:Int)=39*k+8+31+0*q
  constructor
  · rintro ⟨k,a,rfl⟩
    exact ⟨↑k-1,0,by unfold pin;omega,by omega⟩
  rintro ⟨k,q,a,b⟩
  exact ⟨(k+1).toNat,by omega,by unfold pin;omega⟩

variable {z : Train.State} {t : Nat} (e : z.first=Train.paint 0 t)
include e

theorem driven {Q : Type} (c : Code Q) (x : Row) :
    draw c x (attach (clock t) z)=Pitch.drive c x z := by
  funext i
  simp only [draw,Pitch.drive,Pitch.arm,view,attach,e,read31]

theorem through (L : Nat) (mask : Bits) (x : Row) :
    update L mask x (attach (clock t) z)=attach (clock (t+1)) (Train.step L mask x z) := by
  simp only [update,Train.step,Train.departure,view,attach,clock,e,read0]

end Rule30.Penta.Pitch.Wire.Pilot
