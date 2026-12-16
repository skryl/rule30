import Rule30.QuickLibrarySteerSwitchProgram
import Rule30.FlarePinMovie

namespace Rule30.Quick.Seven.Library.Steer.Switch.Bell
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue

/-! The common western preparation is chosen without a register
bit. Two final ticks carry the complement of the data straight
into a Flare Pin. -/

def stub (j : Int) : Row := fun i => if i=j then false else wall j i
def edge (j : Int) : Row := splice (j-1) (Flare.Pin.install (stub j) 2 (j-1)) (wall j)

theorem upper (j i : Int) (l : j-3≤i) : edge j i=wall j i := by
  rw [edge,splice]
  split
  · rw [Flare.Pin.install,if_neg (by omega),stub,if_neg (by omega)]
  rfl

variable {x : Row} {j : Int} {s : Bool}

theorem opened (h : ∀i<j,x i=edge j i) (u : x j=false) (p : x (j+1)=s) :
    Port (run x 2) (j-1) ∧ run x 2 (j-1)=(!s) := by
  constructor
  · have e : ∀i<j-1,run x 2 i=run (Flare.Pin.install (stub j) 2 (j-1)) 2 i := by
      intro i l
      apply light_cone
      intro k _ b
      by_cases a : k<j
      · rw [h k a,edge,splice,if_pos (by omega)]
      have : k=j := by omega
      subst k
      rw [u,Flare.Pin.install,if_neg (by omega),stub,if_pos rfl]
    have a : Port (run (Flare.Pin.install (stub j) 2 (j-1)) 2) (j-1) := Flare.Pin.holds ..
    refine ⟨fun i l => by rw [e _ (by omega),a.1 _ l],?_⟩
    rw [←a.2]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases z : i<9
    · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,e _ (by omega)]
    have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r)]
  have l (n : Int) (a : 0<n) (b : n≤3) : x (j-n)=base (-n) := by
    rw [h _ (by omega),upper _ _ (by omega),wall,show j-n-j= -n by omega]
  rw [run,run,Rule30.step,show j-1-1=j-2 by omega,Int.sub_add_cancel,
      Rule30.step,Rule30.step,Rule30.step,show j-2-1=j-3 by omega,
      show j-2+1=j-1 by omega,show j-1-1=j-2 by omega,Int.sub_add_cancel]
  change localRule (localRule (x (j-3)) (x (j-2)) (x (j-1)))
    (localRule (x (j-2)) (x (j-1)) (x j)) (localRule (x (j-1)) (x j) (x (j+1)))=_
  rw [l _ (by decide) (by decide),l _ (by decide) (by decide),l _ (by decide) (by decide),u,p]
  cases s <;> decide

end Rule30.Quick.Seven.Library.Steer.Switch.Bell
