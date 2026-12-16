import Rule30.MovingReelReflexRelay

/-!
A fixed spatial marker accompanies the gated output and occurs
nowhere else at the station, even after the last prepared bit.
-/
namespace Rule30.MovingReel.Reflex
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Cancel.Feedback (wall)
open Center.Reverse (word)
open Sieve (site Ready)
open Pulse (pair send cell along)
open Reed (Slot sky)

def Tip (y : Row) := ∀j> (-18:Int),j<6 → y j=wall j

variable {p : Slot} {u : Bool} {i t : Nat} {z y : Row}

theorem fixedPair (a : Tip y) (p : Slot) (u : Bool) (l : i≤23) : pair (plan p u) y i=pair (plan p u) wall i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pair,pair,ih (by omega),a _ (by unfold site;omega) (by unfold site;omega)]

theorem literal (a : Tip y) (p : Slot) (u : Bool) (l : i≤23) (h : t<77) :
    cell (plan p u) y i t=cell (plan p u) wall i t := by
  rw [Pulse.cell,Pulse.cell,if_pos (show t<(plan p u).n from h),if_pos (show t<(plan p u).n from h),fixedPair a p u l]

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

private theorem fixed (p : Slot) (u : Bool) (i : Fin 23) : cell (plan p u) wall i.val 0=wall (site i.val) := by
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> cases u <;> decide +revert +kernel

theorem tip (a : Tip y) (p : Slot) (u : Bool) : Tip (send (plan p u) y) := by
  intro j l h
  have q := fixed p u ⟨(5-j).toNat,by omega⟩
  dsimp only at q
  rw [send,if_pos h,literal a p u (by omega) (by decide),q,
    show site (5-j).toNat=j by unfold site;omega]

def mark (z : Row) := word z (-17) 23=0x555554
def sample (p : Slot) (u : Bool) (t : Nat) : Row := fun j=>cell (plan p u) wall (5-j).toNat t

private theorem signature (p : Slot) (u : Bool) (k : Fin 77) :
    word (sample p u k.val) (-17) 23=0x555554 ↔ k.val=44 := by
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> cases u <;> decide +revert +kernel

theorem timing (f : Ready z (send (plan p u) y)) (a : Tip y) (l : t<77) :
    mark (run z t) ↔ t=44 := by
  have h : word (run z t) (-17) 23=word (sample p u t) (-17) 23 := by
    apply Center.words_equal
    intro i v
    rw [←show site (22-i)=(-17:Int)+↑i by unfold site;omega,
      (along f (Nat.le_of_lt l)).left,literal a p u (by omega) l,sample,
      show (5-site (22-i)).toNat=22-i by unfold site;omega]
  rw [mark,h]
  exact signature _ _ ⟨t,l⟩

private theorem noMark (k : Fin 11) : word (sky k.val) (-17) 23 ≠ 0x555554 := by
  decide +revert +kernel

theorem still (f : Ready z Gauge.base) (t : Nat) : ¬mark (run z t) := by
  have h : z=Cancel.Feedback.Cascade.mask 314 z := by
    funext j
    rw [Cancel.Feedback.Cascade.mask]
    split
    · exact f.1 _ (by omega)
    rfl
  have g := (Cancel.Feedback.Cascade.Stamp.after f.2 t).1
  rw [mark,h,Center.words_equal (y:=sky ((314+t)%11)) (b:= -17)
    (fun i l=>g _ (by omega))]
  exact noMark ⟨_,by omega⟩

end Rule30.MovingReel.Reflex
