import Rule30.TrackLyricWestProbeStretch

/-! A fresh interval is strictly between the previous boundary and
the next reading, inclusive at the right end only. Its diagonal spans
the physical western edge, regardless of all earlier samples. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1400

def beginTime (p : CTS.Program) (N : Nat) := 32*period p*8^N
def initial (p : CTS.Program) (N : Nat) := stamp p 1 (N+12) (Clock.boot p N)
def wide (p : CTS.Program) (w : Word) (s u : Nat) := 2*s+extent p w+2≤u
def rawData (f : Nat → Pair) (s r : Nat) := (List.range r).map fun i => f (s+i+1)
def measure (p : CTS.Program) (v : List Pair) :=
  peel (gauge p (prepare (fun i => v[i]?.getD blank) (v.length-1)))

variable {p : CTS.Program} {P w v : Word} {k n m t s r u : Nat} {f : Nat → Pair}

theorem firstWide (p : CTS.Program) (w : Word) :
    wide p w (beginTime p w.length) (initial p w.length) := by
  have g := Nat.mul_le_mul_left (period p) (West.size w)
  have a := Nat.mul_pos (positive p) (Nat.pow_pos (n:=w.length) (by decide : 0<8))
  rw [wide,beginTime,extent,Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,←period,
    initial,stamp,Clock.boot,Nat.mul_add (period p) 1,
    ←Nat.mul_assoc (period p) (8^w.length),Nat.mul_assoc 32]
  omega

theorem laterWide (o : opening p w k t) (l : large p w k) (u : Nat) :
    wide p w (date p w k t) (date p w (k+1) u) := by
  have a := Nat.mul_le_mul_left (period p) (rise (n:=Empty.tailAt p w k) (m:=Empty.tailAt p w (k+1)) k (lengthNext p w k))
  rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.pow_succ 8,←Nat.mul_assoc (period p) (8^_)] at a
  have d := inside o l
  have y := Roll.passed o
  rw [wide,date,stamp,date,stamp]
  omega

theorem pos (e : wide p w s u) : s<u := by unfold wide at e;omega

theorem ingest (f : Nat → Pair) (s r : Nat) :
    rawData f s (r+1)=rawData f s r++[f (s+r+1)] := by
  simp only [rawData,List.range_succ,List.map_append,List.map_singleton]

theorem suffix (f : Nat → Pair) (s r : Nat) :
    prepare (fun i => (rawData f s (r+1))[i]?.getD blank) ((rawData f s (r+1)).length-1)=
      prepare (recent f (s+(r+1)) r) r := by
  rw [show (rawData f s (r+1)).length-1=r by simp [rawData]]
  have e : record (fun i => (rawData f s (r+1))[i]?.getD blank) r=
      record (recent f (s+(r+1)) r) r := by
    apply previous
    intro j l
    have h : j<(rawData f s (r+1)).length := by simp [rawData];omega
    rw [List.getElem?_eq_getElem h,Option.getD_some,recent,if_pos l]
    simp only [rawData,List.getElem_map,List.getElem_range]
    rw [show s+(r+1)-r+j=s+j+1 by omega]
  rw [prepare,prepare,e]

theorem measuredRank (o : opening p w k t) (a : 0<k) (l : large p w k)
    (b : wide p w s (date p w k t)) (e : date p w k t=s+r) :
    measure p (rawData (trace p w) s r)=Queue.body w+1+scale k (line p w k) := by
  have y := pos b
  cases r with
  | zero => omega
  | succ r =>
    have c := evenTick o
    have z := (measured o).1
    have d : Queue.stamp p w=period p*(Queue.body w+1)+1 := by
      rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul];rfl
    let n := Empty.tailAt p w k
    have f : (period p*shift k n)%2=0 := by
      rw [units,Nat.mul_assoc]
      omega
    have h : 2*size (s+(r+1)) (extent p w)-2=
        period p*(Queue.body w+1+scale k (line p w k)+shift k n) := by
      rw [size,extent,Nat.mul_add,Nat.mul_add]
      change t+period p*shift k n=_ at e
      omega
    rw [e] at b
    unfold wide at b
    rw [measure,suffix,gauge,trace,short (edge p w) (by omega) (by omega),
      h,Nat.mul_div_cancel_left _ (positive p)]
    exact rank a l

end Rule30.TrackLyric.West.Probe.Stretch
