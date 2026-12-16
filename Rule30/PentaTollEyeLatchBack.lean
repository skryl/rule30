import Rule30.PentaTollEyeLatchSeam

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Restart (under realized)
open Rule30.Ruler (frame)
open Rule30.Diagonal.Packets.Spatial (cone)

def pairWord (a b : Bool) := a.toNat+2*b.toNat
def edgeCode (t : Nat) := pairWord (fixed (board false false) t 0)
  (fixed (board false false) t 1)

theorem edgeCodeAt (t i : Nat) (l : i<2) :
    (edgeCode t).testBit i=fixed (board false false) t i := by
  have a : ∀u v,(pairWord u v).testBit 0=u ∧ (pairWord u v).testBit 1=v := by decide
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact (a _ _).1
  exact (a _ _).2

/-- No control or data bit enters the choice of the western extension. -/
def extension (y : Row) := under edgeCode 0 139074 y

def connect (y : Row) (q b : Bool) : Row := fun i =>
  if i< -139074 then extension y i else board q b i


theorem front (y : Row) (q b : Bool) :
    Region (connect y q b) (wire (word q b)) := by
  intro i k
  rw [connect,if_neg (by omega)]
  exact packed q b _ k

theorem joint (y : Row) (q b u r : Bool) :
    isolated (connect y q b) (connect y u r) := by
  intro i k
  rw [connect,connect];split
  · rfl
  exact common q b u r i k

theorem inserts (y : Row) {q b : Bool} (h : Locked q b) :
    Routing.Op.LeftEq (run (connect y q b) 139074) y := by
  refine realized (x:=connect y q b) (t:=0) (d:=139074) (j:=0) (c:=edgeCode) ?_ ?_
  · intro i l
    rw [run,connect,if_pos (by omega),extension]
  intro t l i k
  rw [edgeCodeAt t i k,h t l i k]
  rw [Nat.zero_add,show (0:Int)-↑(139074:Nat)-↑(0:Nat)= -139074 by decide]
  apply cone (i:= -139074+↑i) (j:= -139074+↑i)
  intro a _
  rw [connect,if_neg (by omega)]

theorem marks (y : Row) (q b : Bool) : Signals (connect y q b) q b :=
  allTails (front y q b)

end Rule30.Penta.Toll.EyeLatch
