import Rule30.GridRevisitQuartGate

/-!
A stationary two-bit population register. The low bit of the previous
state changes the carry into the high bit. Both bits affect a later
instruction through the same generated delay. The program supplied
to the west is identical on all four input states.
-/
namespace Rule30.Grid.Revisit.Quart
open HiddenTile
open Fir (view)
open Routing.Op (LeftEq)
open Holly.Home (issue Flight)

structure Job where
  data : List Bool
  floor : Nat
  table : Face.Index → State

namespace Job

def legal (a : Job) (s : State) := a.floor≤a.data.count true+s.val
def bucket (a : Job) (s : State) := Face.clamp (rest a.data a.floor s.val)
def step (a : Job) (s : State) := a.table (a.bucket s)
def travel (a : Job) := 6657+114*a.data.length-17*a.floor
def landing (a : Job) := 1152+cut a.data a.floor+217
def duration (a : Job) := a.landing+(12017+10*a.travel)
def point (a : Job) := -844+port a.data a.floor-61

def decode (i : Holly.Value) : Face.Index := [4,3,0,0,2,0,1,0][i.val]!
def write (a : Job) : Holly.Map := fun i => entry (a.table (decode i))
def load (a : Job) (y : Row) :=
  send (beam a.data a.floor (receive (issue a.travel a.write y)))

theorem restored (a : Job) (i : Face.Index) : a.write (Face.code i)=entry (a.table i) := by
  rw [write,(by decide : ∀i : Face.Index,decode (Face.code i)=i) i]

theorem geometry {a : Job} {s : State} (h : a.legal s) :
    40≤a.travel ∧ a.point+(↑a.travel-5752)=0 ∧
    a.duration+153*a.floor=79956+1854*a.data.length := by
  have l := List.count_le_length (a:=true) (l:=a.data)
  have k := s.isLt
  change s.val<4 at k
  unfold legal at h
  unfold point port atRay duration landing cut travel
  rw [Pace.length]
  omega

end Job

variable {x y : Row} {a : Job} {s : State}

def At (x : Row) (s : State) (y : Row) := Holly.Packet x y (entry s)

theorem At.bits (h : At x s y) :
    x 4=s.val.testBit 1 ∧ x 7=s.val.testBit 0 := read h

theorem At.landed (h : At x s (a.load y)) (g : a.legal s) :
    Holly.Packet (view (run x a.landing) a.point) (issue a.travel a.write y)
      (Face.code (a.bucket s)) := by
  unfold Job.load at h
  have p := started h
  have q := measured p.1 p.2 g
  have b := received q.1 q.2
  rw [Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,view_add,view_add,
    show (-844:Int)+(port a.data a.floor+ -61)=a.point by unfold Job.point;omega,
    show 1152+(cut a.data a.floor+217)=a.landing by unfold Job.landing;omega] at b
  exact b

theorem At.advance (h : At x s (a.load y)) (g : a.legal s) :
    At (run x a.duration) (a.step s) y := by
  have p := Job.geometry g
  have f : Flight (view (run x a.landing) a.point) a.travel (Face.code (a.bucket s))
      a.write y := ⟨p.1,h.landed g⟩
  have q := f.output
  rw [Fir.view_run,←run_add,view_add,p.2.1,a.restored] at q
  have zero (x : Row) : view x 0=x := by funext i;rw [view,Int.zero_add]
  rw [zero] at q
  exact q

theorem initial (y : Row) (s : State) : At (Holly.pack y (entry s)) s y :=
  Holly.packed _ _

theorem stationary (a : Job) (y : Row) (s : State) (g : a.legal s) :
    let x := Holly.pack (a.load y) (entry s)
    (x 4=s.val.testBit 1 ∧ x 7=s.val.testBit 0) ∧
    (run x a.duration 4=(a.step s).val.testBit 1 ∧
      run x a.duration 7=(a.step s).val.testBit 0) ∧
    LeftEq (run x a.duration) y := by
  have z := initial (a.load y) s
  have r := z.advance g
  exact ⟨z.bits,r.bits,r.1⟩

end Rule30.Grid.Revisit.Quart
