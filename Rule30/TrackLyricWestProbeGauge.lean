import Rule30.TrackLyricWestProbeRead

/-! The reader is initialized once, after the left edge is in range.
At each genuine launch its finite support determines both the symbol
and, on a nonempty result, the exact duration of the next command. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1350

def extent (p : CTS.Program) (w : Word) := 2*Queue.stamp p w
def trace (p : CTS.Program) (w : Word) := signal ((Queue.code p).row w)
def gauge (p : CTS.Program) (a : Meter) := (2*a.high-2)/period p
def gap (p : CTS.Program) (h : Nat) (b : Bool) :=
  let i := 3*index h
  period p*(Queue.skip i b+8^(Empty.width h)*Queue.body (Queue.production p i b))
def delay (p : CTS.Program) (a : Meter) :=
  let h := gauge p a
  (read h).map (gap p h)

variable {p : CTS.Program} {w v : Word} {k s n h t : Nat} {b : Bool}

theorem edge (p : CTS.Program) (w : Word) :
    Center.Edge ((Queue.code p).row w) (-↑(extent p w)) := by
  have z := west p w 0
  rw [run,Queue.start] at z
  simpa [extent] using z

theorem early (P v : Word) :
    extent (table P) (true::v)≤Clock.boot (table P) (true::v).length := by
  let p := table P
  let w := true::v
  have a := Nat.mul_le_mul_left (period p) (West.size w)
  have b := positive p
  have d := Nat.le_mul_of_pos_right (period p) (Nat.pow_pos (n:=w.length) (by decide : 0<8))
  change extent p w≤Clock.boot p w.length
  rw [extent,Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,←period,
    Clock.boot,Nat.mul_add (period p) 1,Nat.mul_one,←Nat.mul_assoc (period p)]
  omega

theorem evenTick (o : opening p w k t) : t%2=0 := by
  have z := Nat.mod_add_div t (period p)
  rw [Clock.sync o,Nat.zero_add] at z
  change (Queue.panel p).e.period*16*(t/period p)=t at z
  rw [Nat.mul_right_comm] at z
  omega

theorem physical (l : extent p w≤s) (o : opening p w k (s+n)) :
    gauge p (meter (trace p w) s n)=Queue.body w+1+scale k (line p w k) := by
  have u := (measured o).1
  have a := evenTick o
  have z : 2*size (s+n) (extent p w)-2=period p*(Queue.body w+1+scale k (line p w k)) := by
    have b : Queue.stamp p w=period p*(Queue.body w+1)+1 := by
      rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul];rfl
    rw [size,extent,Nat.mul_add (period p)]
    omega
  rw [gauge,trace,streaming (edge p w) l]
  change (2*size (s+n) (extent p w)-2)/period p=_
  rw [z,Nat.mul_div_cancel_left _ (positive p)]

theorem stop (l : extent p w≤s) (o : opening p w k (s+n)) (e : line p w k=[]) :
    delay p (meter (trace p w) s n)=none := by
  simp only [delay,reading (physical l o),e]
  rfl

theorem more (l : extent p w≤s) (o : opening p w k (s+n)) (a : Empty.expanded p w k)
    (z : w≠[]) (e : line p w k=b::v) :
    delay p (meter (trace p w) s n)=some (period p*Queue.cost p (3*k) b v) := by
  have u := physical l o
  have r := field u z a (by rw [e];simp)
  simp only [delay,reading u,e,List.head?_cons]
  change some (gap p (gauge p (meter (trace p w) s n)) b)=_
  simp only [gap,decoded u,r,e]
  rw [Queue.cost,Queue.limit,
    show 3*k+3+3*v.length=3*(k+(b::v).length) by simp;omega,Nat.pow_mul]

end Rule30.TrackLyric.West.Probe
