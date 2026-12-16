import Rule30.MarchVaultRoute

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same tick)
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First pulse)
open Packet (Has evolve)
open Plan.Packed (join)
open ForwardLoom.Braid (view_run)

variable {z : Row} {a i q d : Int} {t L : Nat}

/-! The listener occupies cell zero, independent of both delays,
the truth table and the data bits. -/

def alarmSeed (n m : Nat) (f : Fin 16) (x y : Bool) :=
  view (source n m f x y) (ear (count n m))

theorem listener (t : Nat) :
    pulse (view z i) 0 t ↔ pulse z i t := by
  simp only [pulse,view_run,view,Int.add_zero]

theorem exactTime (n m : Nat) (f : Fin 16) (x y : Bool) (h : eval f x y=true) :
    First (alarmSeed n m f x y) 0 (report (count n m)) := by
  have r := route n m f x y
  rw [h] at r
  exact ⟨(listener _).mpr r.ring.1,fun t l p=>r.ring.2 t l ((listener _).mp p)⟩

theorem noTime (n m : Nat) (f : Fin 16) (x y : Bool) (h : eval f x y=false)
    (t : Nat) : ¬pulse (alarmSeed n m f x y) 0 t := by
  have r := route n m f x y
  rw [h] at r
  exact fun p=>r.quiet t ((listener _).mp p)

theorem detects (n m : Nat) (f : Fin 16) (x y : Bool) :
    (∃t,pulse (alarmSeed n m f x y) 0 t) ↔ eval f x y=true := by
  constructor
  · rintro ⟨t,h⟩
    cases b : eval f x y with
    | false => exact (noTime n m f x y b t h).elim
    | true => rfl
  exact fun h=>⟨_,(exactTime n m f x y h).1⟩

def offset (n m : Nat) : Int := 1001*↑(count n m)+17

theorem flanks (n m : Nat) (f : Fin 16) (x y : Bool) (j : Int) :
    (j < 156*↑(count n m)+17 → alarmSeed n m f x y j=bit (235+j)) ∧
    (offset n m+10≤j → alarmSeed n m f x y j=false) := by
  constructor
  · intro h
    rw [alarmSeed,view,(route n m f x y).1 _ (by unfold ear;omega)]
    exact same (by unfold ear;omega)
  intro h
  rw [alarmSeed,view]
  exact blank _ _ _ (by unfold ear;unfold offset at h;omega)

theorem literal (n m : Nat) (f : Fin 16) (x y : Bool) :
    alarmSeed n m f x y (offset n m+3)=x ∧ alarmSeed n m f x y (offset n m+4)=y := by
  simp only [alarmSeed,view,show ear (count n m)+(offset n m+3)=3 by unfold ear offset;omega,
    show ear (count n m)+(offset n m+4)=4 by unfold ear offset;omega]
  exact inputs _ _ _

theorem common (n m : Nat) (f : Fin 16) (x y u v : Bool) (j : Int)
    (h : j≠offset n m+3) (g : j≠offset n m+4) :
    alarmSeed n m f x y j=alarmSeed n m f u v j := by
  unfold alarmSeed view source
  apply shared <;> unfold offset at h g <;> unfold ear <;> omega

end Rule30.MovingReel.March.Vault
