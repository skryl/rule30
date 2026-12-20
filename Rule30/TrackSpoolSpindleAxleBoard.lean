import Rule30.TrackSpoolSpindleAxleStock

/-!
The westernmost lane of the complete eight-phase board runs an
arbitrary serialization followed by the adapter. All other lanes and
every existing command projection keep their physical addresses.
-/
namespace Rule30.TrackSpool.Spindle.Axle
open Watch.Four.Rail.Fifo.Compact
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option maxHeartbeats 650000
set_option maxRecDepth 5400

def balance (r : Nat) := (16-r%12)%12
def suffix (n k : Nat) := passes n ++ [last (Weighted.back tune) k]
def setup (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) :=
  stock (Weighted.back tune) (Tap.command P r D a ++ passes (balance r))
def board (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) : Row := fun z =>
  if z< -8 then setup P r D a (-9-z).toNat else Tap.board P r D a 0 w z
def date (P : Word) (r m : Nat) := 14*r+24*(P.length+1)+24*m+ticks (balance r)
def edge (P : Word) (r m : Nat) := line (-8-↑(Reel.span P r m)) (balance r)
def bound (P w : Word) (r m : Nat) :=
  (Reel.padded w r).length*Reel.pitch P r m

theorem alignment (P : Word) (r m : Nat) : 12*(date P r m/12)=date P r m := by
  unfold date balance ticks
  omega

theorem multiple (P : Word) (r m : Nat) : 24*(date P r m/24)=date P r m := by
  unfold date balance ticks
  omega

theorem delay (r : Nat) : balance r<12 := Nat.mod_lt _ (by decide)

theorem western (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) :
    Tap.Lane (board P r D a w) (-8) P a 0 r (Tap.bit w a) (D.ops a) (balance r) suffix := by
  constructor
  · intro i l
    rw [board,if_neg (by omega)]
    exact (Tap.western P r D a 0 w).1 _ l
  have s : Loaded (board P r D a w) (-8)
      (Tap.command P r D a ++ passes (balance r)) (Weighted.back tune) := by
    apply install
    intro i
    rw [board,if_pos (by omega),show (-9-((-8:Int)-1-↑i)).toNat=i by omega]
    rfl
  intro k
  rw [suffix,←List.append_assoc]
  exact s k

theorem installed (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) :
    Tap.Bank (board P r D a w) P r D a w := by
  intro i b e
  by_cases h : a=i
  · subst i
    rw [Tap.port,if_pos rfl,←Tap.own e]
    exact (western P r D a w).original
  have g := Tap.installed P r D a 0 w i b e
  rw [Tap.port,if_neg h] at g ⊢
  have pos : (0:Int)≤↑(Reel.pitch P r D.width)*↑i := Int.mul_nonneg (by omega) (by omega)
  constructor
  · intro k l
    rw [board,if_neg (by unfold Reel.atLane;omega)]
    exact g.1 k l
  intro k l
  have v : k<Reel.span P r D.width := by
    rw [Reel.size,D.size] at l
    exact l
  rw [board,if_neg (by unfold Reel.atLane;omega)]
  exact g.2 k l

theorem east (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) :
    Pulse.Blank (board P r D a w) (↑(bound P w r D.width)) := by
  intro i l
  rw [board,if_neg (by omega),Tap.agree _ _ _ _ _ _ (by omega)]
  apply Reel.exterior
  right
  unfold bound at l
  simp only [Reel.padded,List.length_append,List.length_set] at l ⊢
  omega

theorem support (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word)
    (d : Bool) (i : Int) (h : i≠-2) (e : i≠-1) :
    board P r D a (w.set a d) i=board P r D a w i := by
  rw [board,board,Tap.support _ _ _ _ _ _ _ i h e]

end Rule30.TrackSpool.Spindle.Axle
