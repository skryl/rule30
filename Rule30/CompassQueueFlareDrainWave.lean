import Rule30.CompassQueueFlareDrain
import Rule30.CompassQueueFlareHeartbeatPrograms
import Rule30.RecurrentRun

/-!
Place the stationary controller farther east by whole wall periods.
This changes the flight time of a report while keeping its site and
the complete quiet column independent of the input length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
open Pulse (Word)
open Center.Reverse (word)
set_option Elab.async false

def east (n : Nat) (x : Row) : Row := fun j => x (j-13*↑n)
def depth (d : Nat) := 3*d+1
def distance (d : Nat) := 11*(3+7*d)
def data (d i : Nat) := input (depth d) i

/-- Only the input length determines the extra flight distance. -/
def mounted (e : Encoding) (f : Word → Nat) : Encoding :=
  { e with start := fun w => e.start w+13*↑(f w) }

def code : Encoding := mounted Bell.Crest.Scan.Panel.code (fun w => distance (w.length/9))

def board (d i : Nat) := code.row (data d i)

def stamp (j : Nat) := 286*(j/3)+39*(j%3)

variable {x : Row} {n k t d i : Nat}

theorem width (d i : Nat) : (data d i).length=9*d+7 := by rw [data,length,depth];omega

theorem mountedRow (e : Encoding) (f : Word → Nat) (w : Word) :
    (mounted e f).row w=east (f w) (e.row w) := by
  funext j
  rw [Encoding.row,east,Encoding.row]
  simp only [mounted,show j<e.start w+13*↑(f w) ↔ j-13*↑(f w)<e.start w by omega,
    show e.start w+13*↑(f w)-j=e.start w-(j-13*↑(f w)) by omega,
    show j-(e.start w+13*↑(f w))=j-13*↑(f w)-e.start w by omega]

theorem encoded (d i : Nat) :
    board d i=east (distance d) (Bell.Crest.Scan.Panel.code.row (data d i)) := by
  rw [board,code,mountedRow,width,show (9*d+7)/9=d by omega]

theorem translated (x : Row) (n t : Nat) : run (east n x) t=east n (run x t) := by
  funext j
  exact Recurrent.translate _ _ _ _

theorem port (x : Row) (n : Nat) : word (east n x) (site n) 4=word x (site 0) 4 := by
  simp only [word,east,site,Int.natCast_zero,Int.mul_zero,Int.add_zero]
  congr 1 <;> simp only [show (9:Int)+13*n-13*n=9 by omega,
    show (9:Int)+13*n+1-13*n=9+1 by omega,show (9:Int)+13*n+1+1-13*n=9+1+1 by omega,
    show (9:Int)+13*n+1+1+1-13*n=9+1+1+1 by omega]

theorem armedEast (h : Armed x (site 0)) (n : Nat) : Armed (east n x) (site n) := by
  refine ⟨?_,(port ..).trans h.2⟩
  intro j l
  rw [east,h.1 _ (by unfold site at *;omega)]
  congr 1;unfold site;omega

theorem released (x : Row) (n k : Nat) : release (east n x) (site n) k ↔ release x (site 0) k := by
  rw [release,release,translated,port]

theorem delay (h : Armed x (site 0)) (p : first x t) (n : Nat) :
    first (east n x) (t+26*n) := by
  obtain ⟨k,⟨a,b⟩,e⟩ := (h.exact t).mp p
  refine ((armedEast h n).exact _).mpr ⟨k,⟨(released ..).mpr a,?_⟩,?_⟩
  · exact fun j l g => b j l ((released ..).mp g)
  unfold flightTime at *
  omega

theorem none (h : Armed x (site 0)) (s : ¬rings x) (n : Nat) : ¬rings (east n x) := by
  intro g
  obtain ⟨k,l⟩ := (armedEast h n).detector.mp g
  exact s (h.detector.mpr ⟨k,(released ..).mp l⟩)

theorem armed (d i : Nat) : Armed (board d i) (site (distance d)) := by
  rw [encoded]
  exact armedEast (Column.armed _) _

theorem phase (d t : Nat) : Column.Heartbeat.high (distance d) t=Column.Heartbeat.high 0 t := by
  unfold Column.Heartbeat.high Column.idle
  exact same (by unfold Column.offset site distance;omega)

theorem lengthSync (d i : Nat) :
    Bell.Crest.Scan.Panel.tickAt (slot (depth d) i)+15+26*distance d=stamp (finish (depth d) i) := by
  unfold Bell.Crest.Scan.Panel.tickAt slot depth distance stamp finish visit
  unfold slot
  omega

theorem increasing {a b : Nat} (l : a<b) : stamp a<stamp b := by unfold stamp;omega

theorem packetWave (h : i≤depth d) :
    first (board d i) (stamp (finish (depth d) i)+1) := by
  have a := (Bell.Crest.Scan.Panel.hit (k:=slot (depth d) i) (marked h)).2.1
  rw [encoded,←lengthSync,show Bell.Crest.Scan.Panel.tickAt (slot (depth d) i)+15+26*distance d+1=
    Bell.Crest.Scan.Panel.tickAt (slot (depth d) i)+16+26*distance d by omega]
  exact delay (Column.armed _) a _

theorem missed (h : i≤depth d) :
    Column.Heartbeat.breaks (board d i) (stamp (finish (depth d) i)) :=
  Column.Heartbeat.missing (armed ..) (packetWave h)

theorem silent (d : Nat) : ¬rings (board d (depth d+1)) := by
  rw [encoded]
  exact none (Column.armed _) (Bell.Crest.Scan.Panel.range (depth d)).2.2.2.2.1 _

theorem intact (d t : Nat) : run (board d (depth d+1)) t 2=Column.Heartbeat.high 0 t :=
  (Column.Heartbeat.forever (armed ..) (silent d) _).trans (phase ..)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
