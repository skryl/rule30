import Rule30.TrackSpoolQuotientDelayTrailPairGate
import Rule30.TrackSpoolQuotientDelayTrailFence

/-!
This board generates a 0,b,0,d prefix on a protected suffix of
arbitrary length. The two data slots supply one choice each.
At the first sum the bit assigned by the previous command and
the next actual queue head can be varied independently.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open LampStop.Octave
open LampStop.Octave.Rank
open LampStop.Octave.Half
open HiddenFollow.Phase

namespace Pair

def layout : Format := ⟨⟨32,seed⟩,4518,29⟩
def data (b d : Bool) (w : Word) : Code := (1356,!b)::(7680,!d)::layout.slots 0 w
def depth (n : Nat) := layout.level n
def board (b d : Bool) (w : Word) := layout.panel.board (data b d w) (depth w.length)
def date (b d : Bool) (w : Word) := Spread.time (data b d w) (depth w.length)
def pulse (b d : Bool) (w : Word) := frame (board b d w) (date b d w)
def slotsAt (b d : Bool) (w : Word) := frame (pulse b d w) 19

variable (b d : Bool) (w : Word)

theorem fixed :
    (data b d w).map Prod.fst=1356::7680::layout.weights 0 w.length ∧
    (data b d w).map Prod.snd=(b::d::w).map Bool.not := by
  obtain ⟨g,h,_⟩ := layout.active 0 w
  simp [data,g,h]

theorem charged :
    Pace.Halve.value (data b d w)=false.toNat+2*(index b d+layout.pack 0 w) := by
  have t := (layout.active 0 w).2.2
  have h := fit (layout.slots 0 w)
  unfold Pace.Halve.value at t
  unfold data Pace.Halve.value index
  cases b <;> cases d <;> simp [bound,sum] <;> omega

theorem small (b d : Bool) : index b d≤layout.limit := by
  cases b <;> cases d <;> decide

theorem capacity (b d : Bool) : index b d<layout.cap 0 := by
  rw [Format.cap];exact Nat.lt_succ_of_le (small b d)

theorem earliest :
    Spread.mark (pulse b d w) 0 ∧ ∀t<date b d w,¬Spread.mark (frame (board b d w) t) 0 :=
  layout.panel.first _ _

theorem finite :
    ∃r,(∀i,i< -33 → board b d w i=false) ∧ ∀i,r≤i → board b d w i=false :=
  ⟨_,layout.panel.finite _ _⟩

theorem enter :
    layout.Track (pulse b d w) 0 (index b d) w ∧
    Strip (pulse b d w) (-32) 59 (window b d) := by
  obtain ⟨s,z,h,r,j,t,p⟩ := layout.enter _ 12 _ false w (small b d) (by decide) (charged b d w)
  refine ⟨s,?_⟩
  unfold pulse board date depth
  rw [t] at h r ⊢
  exact mounted z h r p

theorem wait :
    ∀t≤29,layout.Keeps (frame (pulse b d w) t) 0 w :=
  fun t l => layout.visible (capacity b d) t l (enter b d w).1

theorem leave :
    let x := slotsAt b d w
    Mid x b d ∧ Sum (frame x 8) b d ∧ Events x b d := by
  obtain ⟨l,r,u⟩ := complete (contact (enter b d w).2).2.2
  have p := u b d
  rw [original l] at p
  exact ⟨l,r,p⟩

theorem trial (h g : Bool) :
    let x := slotsAt b d w
    let z := edit x h g
    z (-19)=h ∧ z (-21)=g ∧ (∀j,j≠ -19 → j≠ -21 → z j=x j) ∧
    (∀t≤10,layout.Keeps (frame z t) 0 w) ∧ Events z h g := by
  have l := (complete (contact (enter b d w).2).2.2).2.2 h g
  refine ⟨by simp [edit,put],by simp [edit,put],?_,?_,l⟩
  · intro j p q
    rw [edit,put,if_neg q,put,if_neg p]
  intro t e
  apply layout.guarded (capacity b d) (enter b d w).1 (r:=19) (by change 19+t≤29;omega)
  intro j a
  change j< -32 at a
  rw [edit,put,if_neg (by omega),put,if_neg (by omega)]
  rfl

end Pair
end Rule30.TrackSpool.Quotient.Delay.Trail
