import Rule30.WatchHeadPilotCycle

/-!
A four-entry program read in parallel. A 402-ray tile supplies
one independently specified Boolean function of four alternatives.
Its first sixty rays agree with a travelling periodic background.
Any number of tiles can therefore be placed side by side. A
29-cell transition to a period-two drive separates this entire
program from the growing lower register.
-/
namespace Rule30.HeadRom
open Packet Plan.Packed

def wall : Nat :=
  0x2fb77a7cc8a65642dd61a1f44605791ee01a5b94ff8e886c93cdde2db2c44f450c1ecaebc04c34d2fec0ac749403411daff1fb98c904885c3

def socket : Nat :=
  0x5f6ef4f9914cac85bac343e88c0af23dc034b729ff1d10d9279bbc5b65889e8a183d95d7809869a5fd8158e92806823b5fe3f731920910b867e41955

def code : Nat → Nat
  | 0 => 0x950c1b8e92a18371d2543fb864a183c74543fb877dbbd3e1d7f8fdcc6482442e1df6ef4f36d5e029e6daff1fb98c904885c3
  | 1 => 0x2fb77a7cc8a65642dd61a18371d250c1e3a2a1fdc32500d0476bc04f375780a79b6af014f36d5e029e6daff1fb98c904885c3
  | 2 => 0x950c1b8e92a18371d254306e3a4a87f70c9403411dabc04f3757929f0ebc04c34d2fec0ac749403411daff1fb98c904885c3
  | 3 => 0x2fb77a79b6af014f36d5e029e6daf013cdd5e4a7cc8a65642dd61a1f446057929f0ebc04f36d5e029e6daff1fb98c904885c3
  | 4 => 0x2fb77a7cc8a65642dd61a1f446057809e6eaf253cdd5e4a7c3af013cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3
  | 5 => 0x2fb77a79b6af014f36d5e029e6dabc053cdb57929f32299590b758687d11815e4a7c3af013cdd5e4a7c3aff1fb98c904885c3
  | 6 => 0x2fb77a7cc8a65642dd61a1f446057809e6eaf253e1d7809e6eaf253cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3
  | 7 => 0x950c1b8e92a18371d254306e3a4a183c74543fb864a18371d250c1ecaebc04c34d2fec0ac749403411daff1fb98c904885c3
  | 8 => 0x950c1b8e92a18371d150fee192860f1d150fa2302bc94f9914cac85bac343e88c0af014f36d5e029e6daff1fb98c904885c3
  | 9 => 0x950c1b8e92a18371d2543078e8a87f70c943078e886c93cdd5e47b80696e53fe3a21b24f36d5e029e6daff1fb98c904885c3
  | 10 => 0x943078e8a87f70c94307b2baf0130d34bfac85bac343fb877dbbd3cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3
  | 11 => 0x943078e8a87f70c94307b2baf0130d34bfb02b1d250c1ecaebc053cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3
  | 12 => 0x2fb77a79b6af014f36d5e029e6dabc053cdb5e0261a697f590b758687d11815e4a7c3af013cdd5e4a7c3aff1fb98c904885c3
  | 13 => 0x943078e8a87f70c9403411daff1fb98c904885c74543fb877dbbd3cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3
  | 14 => 0x950c1b8e92a18371d254306e3a4a860f1d150fee1df6ef4f3757929f0ebc04c34d2fec0ac749403411daff1fb98c904885c3
  | 15 => 0x943078e8a87f70c943078e8a87f70c943078e886c93cdd5e4a7c3af013cdd5e4a7c3af013cdd5e4a7c3aff1fb98c904885c3
  | _ => 0

structure Deck where
  length : Nat
  get : Nat → Fin 16

def tile (d : Deck) (i : Nat) := code (d.get i).val
def lane (i : Nat) : Int := 479+402*↑i
def mark (i : Nat) := lane i+232
def pattern (i : Int) := wall.testBit (i%450).toNat

def seed (d : Deck) : Row := fun j =>
  if j<0 then false else
  if j<479 then socket.testBit j.toNat else
  if j<lane d.length then (tile d ((j-479).toNat/402)).testBit ((j-479)%402).toNat else
  pattern (j-lane d.length)

def live (d : Deck) (s : Nat) := Ruler.frame (seed d) (32*s+1)

theorem common (c : Fin 16) : agree 60 (code c.val) wall=true := by
  decide +revert +kernel

theorem tileCheck (c : Fin 16) :
    agree 402 (evolve (join 1 402 (code c.val) wall) 15) (code c.val)=true := by
  decide +revert +kernel

theorem socketCheck : agree 479 (evolve (join 1 479 socket wall) 30) socket=true := by
  decide +kernel

theorem front (d : Deck) : Has (seed d) 0 479 socket := by
  intro i a
  rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]

theorem card (d : Deck) (i : Nat) (h : i<d.length) :
    Has (seed d) (lane i) 402 (tile d i) := by
  intro j a
  unfold lane
  rw [seed,if_neg (by omega),if_neg (by omega),if_pos (by unfold lane;omega),
    show (479+402*(i:Int)+↑j-479).toNat/402=i by omega,
    show ((479+402*(i:Int)+↑j-479)%402).toNat=j by omega]

theorem link (d : Deck) (i : Nat) (h : i≤d.length) :
    Has (seed d) (lane i) 60 wall := by
  by_cases e : i<d.length
  · exact (card d i e).replace (by decide) (common _)
  rw [show i=d.length by omega]
  intro j a
  rw [seed,if_neg (by unfold lane;omega),if_neg (by unfold lane;omega),if_neg (by omega),
    pattern,show ((lane d.length+↑j-lane d.length)%450).toNat=j by omega]

end Rule30.HeadRom
