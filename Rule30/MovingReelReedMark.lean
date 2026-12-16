import Rule30.MovingReelReedColumn

/-!
A fixed spatial marker accompanies the gated output and occurs
nowhere else at the station, even after the last prepared bit.
-/
namespace Rule30.MovingReel.Reed
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Cancel.Feedback (wall)
open Center.Reverse (word)
open Sieve (site Ready Tip)

variable {p : Slot} {i t : Nat} {z y : Row}

theorem fixedPair (a : Tip y) (p : Slot) (l : i≤22) : pair p y i=pair p wall i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pair,pair,ih (by omega),a _ (by unfold site;omega) (by unfold site;omega)]

theorem literal (a : Tip y) (p : Slot) (l : i≤22) (h : t<66) :
    cell p y i t=cell p wall i t := by
  rw [cell,cell,if_pos h,if_pos h,fixedPair a p l]

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

private theorem fixed (p : Slot) (i : Fin 22) : cell p wall i.val 0=wall (site i.val) := by
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> decide +revert +kernel

theorem tip (a : Tip y) (p : Slot) : Tip (send p y) := by
  intro j l h
  have q := fixed p ⟨(5-j).toNat,by omega⟩
  dsimp only at q
  rw [send,if_pos h,literal a p (by omega) (by decide),q,
    show site (5-j).toNat=j by unfold site;omega]

def mark (z : Row) := word z (-9) 15=0x5554
def sample (p : Slot) (t : Nat) : Row := fun j=>cell p wall (5-j).toNat t

private theorem signature (p : Slot) (k : Fin 66) :
    word (sample p k.val) (-9) 15=0x5554 ↔ k.val=41 := by
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> decide +revert +kernel

theorem timing (f : Ready z (send p y)) (a : Tip y) (l : t<66) :
    mark (run z t) ↔ t=41 := by
  have h : word (run z t) (-9) 15=word (sample p t) (-9) 15 := by
    apply Center.words_equal
    intro i v
    rw [←show site (14-i)=(-9:Int)+↑i by unfold site;omega,
      (along f (Nat.le_of_lt l)).left,literal a p (by omega) l,sample,
      show (5-site (14-i)).toNat=14-i by unfold site;omega]
  rw [mark,h]
  exact signature _ ⟨t,l⟩

def sky (k : Nat) : Row := fun j=>bit (Cancel.color k+(j-6))

private theorem noMark (k : Fin 11) : word (sky k.val) (-9) 15 ≠ 0x5554 := by
  decide +revert +kernel

theorem still (f : Ready z Gauge.base) (t : Nat) : ¬mark (run z t) := by
  have h : z=Cancel.Feedback.Cascade.mask 314 z := by
    funext j
    rw [Cancel.Feedback.Cascade.mask]
    split
    · exact f.1 _ (by omega)
    rfl
  have g := (Cancel.Feedback.Cascade.Stamp.after f.2 t).1
  rw [mark,h,Center.words_equal (y:=sky ((314+t)%11)) (b:= -9)
    (fun i l=>g _ (by omega))]
  exact noMark ⟨_,by omega⟩

end Rule30.MovingReel.Reed
