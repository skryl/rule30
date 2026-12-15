import Rule30.CompassQueueFlareDrainEdit
import Rule30.CompassQueueFlareCutSlot

/-!
A second layout uses literal input cells. For each width there is
one common live row. Each possible exhaustion date is obtained
by changing just one cell of that row at tick zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain.Raw
open Bell.Crest.Scan.Relay (Form Before)
open Cut.Double (testAt)
open Column
set_option Elab.async false

def distance (d : Nat) := 2*Drain.distance d
def code : Encoding := mounted Cut.Double.install (fun w => distance (w.length/9))
def board (d i : Nat) := code.row (data d i)
def stamp (j : Nat) := 572*(j/3)+39*(j%3)
def pin (d : Nat) : Int := 10+13*↑(distance d)
def cell (d i : Nat) : Int := 22+286*↑(slot (depth d) i)+13*↑(distance d)

variable {d i j k : Nat}

theorem aligned (d : Nat) : distance d%11=0 := by unfold distance Drain.distance;omega

theorem encoded (d i : Nat) : board d i=east (distance d) (Cut.Double.install.row (data d i)) := by
  rw [board,code,mountedRow,width,show (9*d+7)/9=d by omega]

theorem form (d i : Nat) : Form (data d i) := ⟨_,_,_,rfl⟩

theorem exactCell (d i : Nat) :
    Cut.Double.slot (depth d) (i+1)+13*↑(distance d)=cell d i := by
  rw [Cut.Double.slot,if_neg (by omega : i+1≠0)]
  unfold cell slot Bell.Crest.Scan.Relay.anchor site
  omega

theorem single (h : i≤depth d) :
    board d i=Copy.flip (board d (depth d+1)) (cell d i) := by
  rw [encoded,encoded,data,input,Cut.Double.singleCell _ _ (by omega)]
  funext j
  let a := Cut.Double.slot (depth d) (i+1)
  have e : j-13*↑(distance d)=a ↔ j=cell d i := by
    have g := exactCell d i
    unfold a;omega
  simp only [east,Copy.flip,show j-13*↑(distance d)=Cut.Double.slot (depth d) (i+1) ↔
    j=cell d i from e]
  rfl

theorem armed (d i : Nat) : Armed (board d i) (site (distance d)) := by
  rw [encoded]
  exact armedEast (Cut.Double.armed _) _

theorem phase (d t : Nat) : Heartbeat.high (distance d) t=Heartbeat.high 0 t := by
  unfold Heartbeat.high idle
  exact same (by have := aligned d;unfold Column.offset site;omega)

theorem lengthSync (d i : Nat) :
    testAt (slot (depth d) i)+15+26*distance d=stamp (finish (depth d) i) := by
  unfold testAt distance Drain.distance stamp finish visit slot depth
  omega

theorem increasing {a b : Nat} (l : a<b) : stamp a<stamp b := by unfold stamp;omega

theorem packetWave (h : i≤depth d) :
    first (board d i) (stamp (finish (depth d) i)+1) := by
  have a := (Cut.Double.hit (k:=slot (depth d) i) (form d i) (marked h)).2.2.2.2.1
  rw [encoded,←lengthSync,show testAt (slot (depth d) i)+15+26*distance d+1=
    Cut.Double.deadline (slot (depth d) i)+26*distance d by unfold testAt Cut.Double.deadline;omega]
  exact delay (Cut.Double.armed _) a _

theorem missed (h : i≤depth d) :
    Heartbeat.breaks (board d i) (stamp (finish (depth d) i)) :=
  Heartbeat.missing (armed ..) (packetWave h)

theorem silent (d : Nat) : ¬rings (board d (depth d+1)) := by
  rw [encoded]
  exact none (Cut.Double.armed _) (Cut.Double.ongoing (depth d)).2.2.1 _

theorem intact (d t : Nat) : run (board d (depth d+1)) t 2=Heartbeat.high 0 t :=
  (Heartbeat.forever (armed ..) (silent d) _).trans (phase ..)

def specification : Receiver board distance stamp :=
  ⟨armed,increasing,missed,silent⟩

theorem byStep (h : i≤depth d+1) (j : Nat) :
    CTS.halted (state (data d i) j) ↔
      ∃ t≤stamp j, Heartbeat.lost (board d i) t :=
  specification.byStep h j

theorem timed (h : i≤depth d+1) (t : Nat) :
    Heartbeat.breaks (board d i) t ↔
    ∃ j, Exhaust (data d i) j ∧ t=stamp j :=
  specification.timed h t

theorem correct (h : i≤depth d+1) :
    let w := data d i
    let x := code.row w
    (Halts CTS.next CTS.halted (CTS.initial program w) ↔ ∃ t,Heartbeat.lost x t) ∧
    (Halts CTS.next CTS.halted (CTS.initial program w) ↔ detects x) ∧
    (∀ t,Heartbeat.breaks x t ↔ ∃ j,Exhaust w j ∧ t=stamp j) :=
  specification.correct h

theorem read (h : Before (data d i) (3*k+1)) :
    run (board d i) (testAt k-1) (pin d)=false ∧
    (state (data d i) (3*k+1)).tape.head?=
      some (!run (board d i) (testAt k) (pin d)) := by
  have a := Cut.Double.readAt (form d i) h
  have p := a.2.2.2.2.1
  rw [Cut.Double.view,Cut.Double.schedule] at p
  rw [encoded,translated,translated,east,east,pin,Int.add_sub_cancel,sameUntil h]
  exact ⟨a.1,p⟩

theorem generated (h : i≤depth d) :
    let w := data d i
    let j := visit (depth d) i
    let t := testAt (slot (depth d) i)
    w.length<j ∧ (writes w j).drop (j-w.length)=true::Relay.copies (depth d) ∧
    run (board d i) t (pin d)=false := by
  have a := Drain.generated h
  have b := (Cut.Double.hit (k:=slot (depth d) i) (form d i) (marked h)).2.2.1
  refine ⟨a.1,a.2.1,?_⟩
  rw [encoded,translated,east,pin,Int.add_sub_cancel]
  exact b

theorem recurring (d k : Nat) (l : 9*d+7≤3*k+1) :
    let w := data d (depth d+1)
    (writes w (3*k+1))[3*k+1-w.length]?=some false ∧
    run (board d (depth d+1)) (testAt k-1) (pin d)=false ∧
    run (board d (depth d+1)) (testAt k) (pin d)=true := by
  have a := read (beforeLive d (3*k+1))
  refine ⟨(Drain.recurring d k l).1,a.1,?_⟩
  rw [encoded,translated,east,pin,Int.add_sub_cancel]
  exact ((Cut.Double.ongoing (depth d)).2.2.2 k).2.1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain.Raw
