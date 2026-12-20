import Rule30.TrackSpoolSpindleAxleDialMeterCycleBoard
import Rule30.TrackSpoolSpindleAxleDialMeterZeroSerial

/-!
A complete serial circuit on one orbit. The last Boolean result is
the initial controller of the signed arithmetic that runs the recurrent
receiver. The left exterior is period two, independently of all data.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
open Ruler (frame)
open Bank (Boot)
open HiddenTile.Restart (Past)
open Zero (Script Valid)
set_option maxHeartbeats 420000
set_option maxRecDepth 6900

def atEnd (j : Int) (n : Nat) := j-↑(span n)
def tail (j : Int) (w : ListOf) (e : Bool) (p : Pair) :=
  place (initial j (cap (chain w))) (fun i=>decide (i%2=0))
    (atEnd j w.length) (elapsed w.length) e p
def head (T : Nat) (s : Script) := Zero.done (Zero.entry T) s
def program (x : Row) (T : Nat) (s : Script) (w : ListOf) (e : Bool) (p : Pair) :=
  Zero.boot x T s (tail (head T s) w e p)
def timeAt (T : Nat) (s : Script) (n : Nat) := Zero.start T+Zero.delay s+elapsed n
def gateAt (T : Nat) (s : Script) (n : Nat) := atEnd (head T s) n
def bound (T : Nat) (s : Script) (n : Nat) :=
  gateAt T s n-54-3*↑(Zero.delay s)-72-3*↑(Meter.base T 0)

variable {j : Int} {x : Row} {T L : Nat} {b e : Bool} {p : Pair} {w : ListOf}

theorem route (h : Start x j (key b) (cap (chain w))) (d : 0≤count w b) :
    Input x (atEnd j w.length) (elapsed w.length+192*(count w b).toNat) (value w b) := by
  obtain ⟨l,a,z⟩ := score w b
  have v := Start.skip (chain w) h
  rw [a] at v
  unfold atEnd
  rw [←l,show elapsed w.length+192*(count w b).toNat=time (chain w) (key b) by omega]
  exact ⟨whole (chain w) h,Zero.endSeam h.tape,v.reg⟩

theorem onTape (h : Zero.Ready x j b) (f : Below x (tail j w e p) j) (d : 0≤count w b) :
    Visit (frame x (elapsed w.length)) (atEnd j w.length) (value w b) e p (count w b).toNat := by
  let z : Row := fun i=>if i<j then initial j (cap (chain w)) i else x i
  have a : Start z j (key b) (cap (chain w)) := by
    refine ⟨(Dial.stockReady _ _).copy (fun _ l=>if_pos l),?_⟩
    intro i l
    rw [show z (j+↑i)=x (j+↑i) from if_neg (by omega)]
    exact h _ l
  have q := receive (Zero.pending (route a d)) (by unfold elapsed;omega)
    (fun i=>decide (i%2=0)) e p
  have u : x=place z (fun i=>decide (i%2=0)) (atEnd j w.length) (elapsed w.length) e p := by
    funext i
    by_cases l : i<j
    · rw [f i l,tail,place,place,show z i=initial j (cap (chain w)) i from if_pos l]
    rw [place,if_neg (by unfold atEnd;omega),if_neg (by unfold atEnd;omega)]
    exact (if_neg l).symm
  rw [u]
  exact q

theorem serial (h : Boot x T L b) (s : Script) (w : ListOf) (e : Bool) (p : Pair)
    (a : Valid s b) (d : 0≤count w (Zero.output s b)) :
    let b' := Zero.output s b
    let y := program x T s w e p
    let r := timeAt T s w.length
    let j := gateAt T s w.length
    Visit (frame y r) j (value w b') e p (count w b').toNat := by
  have u := Zero.serial h s (tail (head T s) w e p) a
  dsimp only
  rw [timeAt,Ruler.add]
  exact onTape u.1 u.2 d

theorem left (x : Row) (T : Nat) (s : Script) (w : ListOf) (e : Bool) (p : Pair)
    (d : 2∣Meter.base T 0) : Past (program x T s w e p) (bound T s w.length) := by
  have u : Past (tail (head T s) w e p) (gateAt T s w.length-54) :=
    fun _ l=>if_pos l
  have f : gateAt T s w.length-54≤Zero.done (Zero.entry T) s := by
    unfold gateAt atEnd head;omega
  have v := Zero.periodic f u
  have l := Zero.west (Zero.entry T) s
  exact Zero.exterior v (j:=address T 0) (by unfold Zero.entry at f l;omega) d _

theorem east (x : Row) (T : Nat) (s : Script) (w : ListOf) (e : Bool) (p : Pair) :
    ∀i,0≤i → program x T s w e p i=x i := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : port T<0 := (Bank.distances T 0).2.2
  rw [program,Zero.boot,Zero.board,if_neg (by unfold address;omega),mount,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle
