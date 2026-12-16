import Rule30.CompassBellApertureSevenSoundPortRivetFreeSeal

/-! Two 168-bit literal inputs differ only at physical site 165.
One receives twenty-four quiet rounds before a generated low-low
pair. The other enters a permanent lock after twenty-six rounds. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def mute : Nat := 0x1489664fdff572d92925dfcf089f4771700a8c24bfe
def loud : Nat := 0x1589664fdff572d92925dfcf089f4771700a8c24bfe

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem muteLock : Seals mute 26 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem loudTrigger : Triggers loud 24 ∧
    (drive (iter loud 24) 20).testBit 0=false ∧
    (drive (iter loud 24) 20).testBit 2=false := by decide +kernel

theorem prepared :
    code.row (bits mute 168)=packed mute ∧ code.row (bits loud 168)=packed loud :=
  ⟨unpack (by decide) (by decide),unpack (by decide) (by decide)⟩

theorem one :
    code.row (bits loud 168)=Sentry.flip (code.row (bits mute 168)) 165 := by
  rw [prepared.1,prepared.2,show loud=mute ^^^ 2^164 by decide]
  funext i
  rw [packed,packed,install,Sentry.flip,Tower.trial]
  by_cases a : i≤0
  · simp [a,show i≠165 by omega,install]
  rw [if_neg a,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases b : i=165
  · subst i
    decide +kernel
  simp [install,a,b,show 164≠i.toNat-1 by omega]

theorem survives :
    (∀t,Healthy (run (code.row (bits mute 168)) t) t) ∧ ¬heard (code.row (bits mute 168)) := by
  rw [prepared.1]
  exact (locked (enter (by decide)) (written _) muteLock).2

theorem lateTrigger :
    let x := code.row (bits loud 168)
    First x 24 ∧ Loss x 649 ∧ (run x 644 1,run x 644 3)=(false,false) := by
  rw [prepared.2]
  have h : Entry (packed loud) := enter (by decide)
  obtain ⟨a,b⟩ := result h (written _) loudTrigger.1
  have c := (written _).contacts h a.1
  rw [input,show 26*24+20=644 by decide] at c
  have d : run (packed loud) 644 1=false := (c 0).trans loudTrigger.2.1
  have e : run (packed loud) 644 3=false := (c 2).trans loudTrigger.2.2
  exact ⟨a,b,congr (congrArg Prod.mk d) e⟩

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
