import Rule30.HiddenTileHollyFourFifoAlarm

/-! Four independently specified writes occupy all slots together.
A separate repeating instruction generates alternate low and high
admissions forever from the live youngest bit. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Fifo
open Recurrent (frame frame_zero frame_add)

def put (b : Bool) : Op := if b then 3 else 0
def writes (w : Nibble) := [put (w.val.testBit 3),put (w.val.testBit 2),
  put (w.val.testBit 1),put (w.val.testBit 0)]
def invert : Stream := fun _ => 1

theorem written (w i : Nibble) : execute (writes w) i=w := by decide +revert +kernel

theorem simultaneous {x y : Row} {i : Nibble} (w : Nibble)
    (g : Held x (carryList (writes w) y) i) : Held (visit x 4) y w := by
  have a := program g
  rw [written] at a
  exact a

theorem admissions {x y : Row} {i : Nibble} (w : Nibble)
    (g : Held x (carryList (writes w) y) i) :
    head (visit x 4)=w.val.testBit 3 ∧ second (visit x 4)=w.val.testBit 2 ∧
    third (visit x 4)=w.val.testBit 1 ∧ last (visit x 4)=w.val.testBit 0 :=
  (simultaneous w g).cells

theorem inverted (i : Nibble) : append 1 i = !i.val.testBit 0 := by
  decide +revert +kernel

theorem alternate {x : Row} {i : Nibble} (h : Live x invert 0 i) (k : Nat) :
    pulse x k = !last (visit x k) := by
  rw [h.incoming,(h.after k).cells.2.2.2]
  exact inverted _

theorem alternateRaw {x : Row} {i : Nibble} (h : Live x invert 0 i) (k : Nat) :
    run x (650*(k+4)+5) (22-300*(↑k+4))= !run x (650*k) (0-300*↑k) := by
  have a := alternate h k
  unfold pulse last visit frame at a
  rw [h.exposed]
  rw [show 13*(50*(k+1))=650*(k+1) by omega,show 13*(50*k)=650*k by omega,
    show (0:Int)-6*↑(50*(k+1):Nat)=0-300*(↑k+1) by omega,
    show (0:Int)-6*↑(50*k:Nat)=0-300*↑k by omega] at a
  exact (show ∀u v : Bool,(!u)=(!(!v)) → u=(!v) by decide) _ _ a

theorem invertExterior : ∃a d,0<d ∧ Birch.Exterior (tape invert 0) a d :=
  Repeats.exterior (p:=invert) (n:=0) (s:=1) ⟨by decide,fun _ _ => rfl⟩

end Rule30.HiddenTile.Holly.Home.Four.Fifo
