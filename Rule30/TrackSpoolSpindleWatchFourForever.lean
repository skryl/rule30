import Rule30.TrackSpoolSpindleWatchFourLoop
import Rule30.TrackSpoolSpindleWatchRingInverse

/-!
One ordinary Rule 30 row. A resident X bit and the arriving
Forward result jointly initialize an unbounded sequence of arbitrary
two-bit transformations. Eventually periodic controllers give fixed
ultimately periodic tails, independent of the drive and the gates.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four
open Ruler (frame)
open StripPlan.Ring (Regular Eventual field)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5400

def seed (c : Stage) (w : Nat → Op) (b : Bool) : Row := fun i =>
  if i<0 then c.pack (field (plates w) 0) (-1-i).toNat
  else if i<8 then (letter b).testBit i.toNat else false

def origin (c : Stage) : Int := 0-↑c.width
def input (c : Stage) (b : Bool) := state (turn c.resident c.cycles) (c.signal b)
def line (c : Stage) (i : Nat) := origin c-18-↑(69*i:Nat)
def date (c : Stage) (i : Nat) := c.ticks+(12+42*i)
def Trace (x : Row) (c : Stage) (w : Nat → Op) (q : State) :=
  ∀i,Active (frame x (12+42*i)) (line c i) w i (orbit w q i)

theorem startStock (c : Stage) (w : Nat → Op) (b : Bool) :
    Mounted (seed c w b) 0 b c ∧
    Armed (frame (seed c w b) c.ticks) (origin c) w (turn c.resident c.cycles) (c.signal b) := by
  have z : X (seed c w b) 0 b := by
    intro i l
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  have u (m : Nat) : Stock (seed c w b) 0 (c.pack (field (plates w) 0)) (c.width+m) := by
    intro i _
    rw [seed,if_pos (by omega),show (-1-((0:Int)-1-↑i)).toNat=i by omega]
  have h := (mount z (u 0)).1
  have v := h.ready.pair
  rw [Stage.atPort] at v
  refine ⟨h,v,?_⟩
  intro i
  have s := h.ready.restored (mount z (u (i+1))).2
  rw [Stage.atPort] at s
  exact s i (by omega)

theorem forever (c : Stage) (w : Nat → Op) (b : Bool) (i : Nat) :
    Active (frame (seed c w b) (date c i)) (line c i) w i (orbit w (input c b) i) := by
  rw [date,Ruler.add]
  exact (startStock c w b).2.run i

theorem clocks {w : Nat → Op} {s l : Nat}
    (h : ∀i,s≤i → w (i+l)=w i) (z : 0<l) :
    Eventual (plates w) (3*s+1) (3*l) := by
  refine ⟨by omega,?_⟩
  intro i u
  cases i with
  | zero => omega
  | succ i =>
    rw [show i+1+3*l=i+3*l+1 by omega,plates,plates,
      show (i+3*l)/3=i/3+l by omega,show (i+3*l)%3=i%3 by omega,h _ (by omega)]

theorem west (c : Stage) {w : Nat → Op} (h : Regular w) :
    Regular (c.pack (field (plates w) 0)) := by
  obtain ⟨s,l,z,g⟩ := h
  have p := StripPlan.Ring.regularField (clocks g z) 0
  obtain ⟨m,d,r,f⟩ := p.before (contact c.resident c.cycles) 0 c.ticks
  refine ⟨m+c.width,d,r,?_⟩
  intro i e
  have u : c.pitch≤c.width := by unfold Stage.width;omega
  rw [Stage.pack,Stage.pack,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),show i+d-c.width=i-c.width+d by omega]
  exact f _ (by omega)

theorem background (c : Stage) {w : Nat → Op} (h : Regular w) :
    ∃m d,0<d ∧ ∀b : Bool,∀i : Nat,
      seed c w b (-1-↑(m+i+d:Nat))=seed c w b (-1-↑(m+i:Nat)) := by
  obtain ⟨m,d,p,v⟩ := west c h
  refine ⟨m,d,p,?_⟩
  intro b i
  rw [seed,seed,if_pos (by omega),if_pos (by omega),
    show (-1-(-1-↑(m+i+d:Nat):Int)).toNat=m+i+d by omega,
    show (-1-(-1-↑(m+i:Nat):Int)).toNat=m+i by omega]
  exact v _ (by omega)

end Rule30.TrackSpool.Spindle.Watch.Four
