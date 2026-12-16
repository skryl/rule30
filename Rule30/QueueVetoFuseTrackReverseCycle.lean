import Rule30.QueueVetoFuseTrackReverse

/-! Two reverse trajectories feed the same cycle. In six ordinary
ticks back, the cycle moves 52 sites west in the physical row. -/
namespace Rule30.QueueVeto.FuseTrack.Reverse
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short invert invert_ok)
set_option maxRecDepth 8192
set_option Elab.async false

abbrev Id := Fin 23
def panelAt : Nat → Panel
  | 0 => ⟨124,22,0x107d19,1⟩
  | 1 => ⟨84,20,0xf91e1,1⟩
  | 2 => ⟨44,12,0xe5e,18⟩
  | 3 => ⟨130,23,0x4a14e1,10⟩
  | 4 => ⟨81,28,0xbd67c52,5⟩
  | 5 => ⟨37,26,0x284bad1,11⟩
  | 6 => ⟨130,33,0x1ed347961,2⟩
  | 7 => ⟨89,25,0x18f2d02,6⟩
  | 8 => ⟨44,21,0x1a3fae,18⟩
  | 9 => ⟨130,33,0x192a614e1,10⟩
  | 10 => ⟨81,33,0xb0367c52,5⟩
  | 11 => ⟨37,33,0x284bad1,11⟩
  | 12 => ⟨124,71,0x2f9c42d6f2d2107d18,7⟩
  | 13 => ⟨78,72,0x841f4627477be47821,13⟩
  | 14 => ⟨26,72,0x47839b9948797de089,5⟩
  | 15 => ⟨125,72,0x97ce216b796913f761,5⟩
  | 16 => ⟨81,72,0x9083e8c4e8eec99812,5⟩
  | 17 => ⟨37,72,0xf7c8f0737330e17ed1,11⟩
  | 18 => ⟨130,69,0x1cbe710b02064c7961,2⟩
  | 19 => ⟨89,64,0x9083e807f0e09d02,6⟩
  | 20 => ⟨44,65,0x1ef91ff25e7ecdfae,18⟩
  | 21 => ⟨130,69,0x1c93b4b26149a614e1,10⟩
  | _ => ⟨81,72,0xd98e87036c70367c52,5⟩

def panel (i : Id) := panelAt i.val

def next (i : Id) : Id :=
  if i.val=11 then 6 else if e : i.val=22 then 5 else ⟨i.val+1,by omega⟩

def hot : Id := 0
def cold : Id := 12

set_option maxHeartbeats 8000000 in
theorem checked : ∀ i : Id,
    Scar (panel i) ∧ Valid (panel i) (panel (next i)) := by decide +kernel

end Rule30.QueueVeto.FuseTrack.Reverse
