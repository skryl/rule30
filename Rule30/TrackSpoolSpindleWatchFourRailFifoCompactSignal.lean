import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactGate

/-!
One Rule 30 input row produces a Forward sweep and a waiting
operand. Their result chooses between a perpetual delayed tag loop
and an absorbing empty tape. The empty test samples two sites on
the moving read schedule.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
open Ruler (frame)
open StripPlan.Ring (Regular field)
set_option maxRecDepth 6500
set_option maxHeartbeats 6400000

def board (c : Stage) (f : Truth) (n : Nat) (b : Bool) : Row := fun i =>
  if i<0 then c.pack (field (setup f n) 0) (-1-i).toNat
  else if i<8 then (letter b).testBit i.toNat else false
def output (c : Stage) (f : Truth) (b : Bool) :=
  f (turn c.resident c.cycles) (c.signal b)
def atRay (c : Stage) (n k : Nat) : Int := origin c-26-↑(shift n*k:Nat)
def atTime (c : Stage) (n k : Nat) := c.ticks+15+duration n*k

theorem boot (c : Stage) (f : Truth) (n : Nat) (b : Bool) :
    let x := board c f n b
    let z := frame x c.ticks
    Mounted x 0 b c ∧ Pair z (origin c) (turn c.resident c.cycles) (c.signal b) ∧
    StripPlan.Ring.Loaded z (origin c) (setup f n) 0 := by
  have z : X (board c f n b) 0 b := by
    intro i l
    rw [board,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  have u (m : Nat) : Stock (board c f n b) 0 (c.pack (field (setup f n) 0)) (c.width+m) := by
    intro i _
    rw [board,if_pos (by omega),show (-1-((0:Int)-1-↑i)).toNat=i by omega]
  have h := (mount z (u 0)).1
  have v := h.ready.pair
  rw [Stage.atPort] at v
  refine ⟨h,v,?_⟩
  intro i
  have s := h.ready.restored (mount z (u (i+1))).2
  rw [Stage.atPort] at s
  exact s i (by omega)

theorem launch (c : Stage) (f : Truth) (n : Nat) (b : Bool) :
    Live (frame (board c f n b) (c.ticks+15)) (origin c-26) n 0 (code (output c f b)) := by
  obtain ⟨_,g,v⟩ := boot c f n b
  rw [Ruler.add]
  exact write g v

theorem read (c : Stage) (f : Truth) (n : Nat) (b : Bool) (k i : Nat) (l : i≤n) :
    let z := frame (board c f n b) (atTime c n k+14*i)
    let j := atRay c n k-↑(24*i:Nat)
    Live z j n i (orbit (code (output c f b)) k) ∧
      (empty z j ↔ output c f b=false ∧ 2≤k) := by
  have h := (launch c f n b).pass k i l
  dsimp only
  rw [atTime,Nat.add_assoc (c.ticks+15),Ruler.add]
  exact ⟨h,h.1.read.2.2.2.trans (silent _ _)⟩

theorem west (c : Stage) (f : Truth) (n : Nat) :
    Regular (c.pack (field (setup f n) 0)) := by
  obtain ⟨m,d,r,p⟩ := (regularSetup f n).before (contact c.resident c.cycles) 0 c.ticks
  refine ⟨m+c.width,d,r,?_⟩
  intro i e
  have u : c.pitch≤c.width := by unfold Stage.width;omega
  rw [Stage.pack,Stage.pack,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),show i+d-c.width=i-c.width+d by omega]
  exact p _ (by omega)

theorem background (c : Stage) (f : Truth) (n : Nat) :
    ∃m d,0<d ∧ ∀b : Bool,∀i : Nat,
      board c f n b (-1-↑(m+i+d:Nat))=board c f n b (-1-↑(m+i:Nat)) ∧
      board c f n b (8+↑i)=false := by
  obtain ⟨m,d,p,v⟩ := west c f n
  refine ⟨m,d,p,?_⟩
  intro b i
  constructor
  · rw [board,board,if_pos (by omega),if_pos (by omega),
      show (-1-(-1-↑(m+i+d:Nat):Int)).toNat=m+i+d by omega,
      show (-1-(-1-↑(m+i:Nat):Int)).toNat=m+i by omega]
    exact v _ (by omega)
  rw [board,if_neg (by omega),if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
