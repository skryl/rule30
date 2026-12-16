import Rule30.DoubleRelayBobbinTrackLatchDuoOfferSchedule
import Rule30.DoubleRelayBobbinTrackLatchDuoTwinStation
import Rule30.DoubleRelayBobbinTrackLatchDuoTwinMount

/-! A finite array of independent NAND visits can precede the two
positive AND contacts. Its final literal input has a blank eastern
tail and every initial row shares a single western period. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false
open Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
  (Cell anchor field interval background ordinary)

def position (m : Nat) : Int := 227+143*↑m
def crop (p : Inputs) (m : Nat) : Inputs := fun k => if k<m then p k else (true,true)

def board (p : Inputs) (m : Nat) (a b c d : Bool) : Row := fun j =>
  if j<position m then line (crop p m) j else Twin.raw (position m) a b c d j

variable {p : Inputs} {k m : Nat} {a b c d : Bool}

theorem cropped (h : prior p m) : board p m a b c d=Twin.raw (position m) a b c d := by
  have g (u : Nat) : prior (crop p m) u := by
    intro j _
    by_cases l : j<m
    · simpa only [go,crop,if_pos l] using h j l
    rw [go,crop,if_neg l]
    rfl
  funext j
  by_cases e : j<position m
  · rw [board,if_pos e,earlier _ (m+2) (g _) (by unfold position at e;unfold address;omega),
      Twin.raw,if_pos e]
    exact same (by unfold position;omega)
  exact if_neg e

theorem prepared (p : Inputs) (m : Nat) (a b c d : Bool) :
    Prepared (board p m a b c d) := by
  intro j r
  rw [board,if_pos (by unfold position;omega),prep _ _ r]

theorem exterior (p : Inputs) (m : Nat) (a b c d : Bool) :
    (∀j<20,board p m a b c d j=bit (38+j)) ∧
    (∀j>position m+13,board p m a b c d j=false) := by
  refine ⟨prepared p m a b c d,fun j e=>?_⟩
  rw [board,if_neg (by omega),Twin.finite _ _ _ _ _ _ e]

theorem installed (p : Inputs) (m : Nat) (a b c d : Bool) (l : k<m) :
    board p m a b c d (address k)=(!(p k).1) ∧
    board p m a b c d (address k+1)=(p k).2 := by
  have z := cells (crop p m) k
  rw [board,board,if_pos (by unfold address position;omega),
    if_pos (by unfold address position;omega)]
  simpa only [crop,if_pos l] using z

theorem panel (l : k<m) (h : prior p k) :
    Cell (board p m a b c d) (anchor k) (!(p k).1) (p k).2 := by
  have q : prior (crop p m) k := by
    intro j e
    simpa only [go,crop,if_pos (show j<m by omega)] using h j e
  have g := localCell q
  have v : crop p m k=p k := if_pos l
  rw [v] at g
  intro j e
  rw [board,if_pos (by have := (interval k).1;unfold position;omega)]
  exact g _ e

theorem stage (l : k<m) (h : prior p k) (a b c d : Bool) :
    Free (run (board p m a b c d) (11+286*k)) ∧
    run (board p m a b c d) (11+286*k) 17=(!go p k) := by
  rw [show 11+286*k=11*index k by unfold index;omega]
  exact contact (prepared p m a b c d) (panel l h)

theorem skipped (l : k<m) (e : Failed p k) (a b c d : Bool) :
    first (board p m a b c d) (40+286*k) := by
  rw [show 40+286*k=11*index k+29 by unfold index;omega]
  exact (timing (p:=p) (panel l e.1)).2.mpr e.2

theorem alignment (m : Nat) : Twin.Aligned 0 (position m) := by
  unfold Twin.Aligned position
  omega

theorem received (h : prior p m) (a b c d : Bool) :
    Twin.Loaded (board p m a b c d) (position m) a b c d := by
  rw [cropped h]
  exact Twin.direct ..

theorem tail (h : prior p m) (a b c d : Bool) :
    Shutter.Verdict (board p m a b c d) (Twin.date 0 (position m) (a && b))
      ((a && b) || (c && d)) :=
  Twin.verdict (alignment m) (received h a b c d)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
