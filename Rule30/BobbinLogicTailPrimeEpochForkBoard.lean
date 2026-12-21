import Rule30.BobbinLogicTailPrimeEpochForkOutput

/-!
The literal multiplexer. Apart from the three sites 65, 70 and 77
all initial cells are common to all eight settings. Sites 78 and
farther east can be blank. The first 122 cells allow an arbitrary
continuation at and beyond 122.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


def row (w : Nat) (s : Nat → Bool) : Row := fun j =>
  if j<0 then stock j else if j<122 then w.testBit j.toNat else s (j.toNat-122)

def board (c a b : Bool) := row (program c a b) (fun _ => false)

theorem installed (w : Nat) (s : Nat → Bool) : Holds (row w s) 122 w := by
  constructor
  · exact fun _ h => if_pos (by omega)
  intro j l
  rw [row,if_neg (by omega),if_pos (by omega),show (↑j:Int).toNat=j by omega]

private theorem constants : ∀(c a b : Bool) (j : Fin 122),
    (program c a b).testBit j.val=
      if j.val=65 then c else if j.val=70 then b else if j.val=77 then a else
      if j.val<78 then (program false false false).testBit j.val else false := by
  decide +kernel

theorem layout (c a b : Bool) (j : Int) :
    board c a b j=if j<0 then stock j else if j=65 then c else if j=70 then b else
      if j=77 then a else if j<78 then (program false false false).testBit j.toNat else false := by
  rw [board,row]
  by_cases l : j<0
  · rw [if_pos l,if_pos l]
  rw [if_neg l,if_neg l]
  by_cases h : j<122
  · rw [if_pos h]
    have g := constants c a b ⟨j.toNat,by omega⟩
    dsimp only at g
    simpa only [show j.toNat=65 ↔ j=65 by omega,show j.toNat=70 ↔ j=70 by omega,
      show j.toNat=77 ↔ j=77 by omega,show j.toNat<78 ↔ j<78 by omega] using g
  simp [h,show j≠65 by omega,show j≠70 by omega,show j≠77 by omega,show ¬j<78 by omega]

theorem mux (c a b : Bool) (s : Nat → Bool) :
    stream (row (program c a b) s) c (pick c a b) :=
  outputs (selects (installed _ _))

theorem physical (c a b : Bool) (j : Nat) :
    reading (board c a b) (108+6*j) c (value (pick c a b) j) :=
  mux c a b (fun _ => false) j

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
