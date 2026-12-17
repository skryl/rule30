import Rule30.TrackLyricWestProbeWide

/-! At each decision discard the entire record and retain a single
countdown. During a wait, merely append the two new raw bits. The
reply receives only the current finite word. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def duration (p : CTS.Program) (h : Nat) (a : Bool) :=
  let k := index h
  let n := Empty.width h
  let m := n+(Queue.production p (3*k) a).length
  gap p h a+period p*shift (k+1) m-period p*shift k n
def reply (p : CTS.Program) (v : List Pair) :=
  let h := measure p v
  (read h).map (duration p h)
abbrev State := Option (Nat × List Pair)
def update (p : CTS.Program) (z : Pair) : State → State
  | none => none
  | some (0,v) => (reply p v).map fun d => (d-1,[z])
  | some (d+1,v) => some (d,v++[z])
def live (p : CTS.Program) (f : Nat → Pair) (b q : Nat) : Nat → State
  | 0 => some (q,[])
  | j+1 => update p (f (b+j+1)) (live p f b q j)
def pulse (p : CTS.Program) (f : Nat → Pair) (b q j : Nat) :=
  live p f b q j≠none ∧ live p f b q (j+1)=none

variable {p : CTS.Program} {w v : Word} {k b q i j r d t s h : Nat}
  {f : Nat → Pair} {u : List Pair} {a : Bool}

theorem lengthened (e : line p w k=a::v) (z : w≠[]) (l : large p w k)
    (y : h=Queue.body w+1+scale k (line p w k)) :
    date p w k t+duration p h a=date p w (k+1) (t+period p*Queue.cost p (3*k) a v) := by
  have c : index h=k := decoded y
  have g : Empty.width h=Empty.tailAt p w k :=
    field y z (by unfold large Empty.tailAt at l;omega) (by rw [e];simp)
  have x : gap p h a=period p*Queue.cost p (3*k) a v := by
    rw [gap,c,g,Queue.cost,Queue.limit,Empty.tailAt,e,
      show 3*k+3+3*v.length=3*(k+(a::v).length) by simp;omega,Nat.pow_mul]
  have y := Nat.mul_le_mul_left (period p) (rise (n:=Empty.tailAt p w k)
    (m:=Empty.tailAt p w (k+1)) k (lengthNext p w k))
  rw [Nat.mul_add,Nat.mul_left_comm _ 2] at y
  rw [date,stamp,duration,x,c,g,←advanceTail e,date,stamp]
  omega

theorem speak (o : opening p w k t) (a : 0<k) (l : large p w k)
    (b : wide p w s (date p w k t)) (e : date p w k t=s+r) :
    read (measure p (rawData (trace p w) s r))=(line p w k).head? :=
  reading (measuredRank o a l b e)

theorem waitFor (e : live p f b q j=some (d,rawData f s r)) (h : b+j=s+r) :
    live p f b q (j+d)=some (0,rawData f s (r+d)) := by
  induction d generalizing j r with
  | zero => exact e
  | succ d ih =>
    have y : live p f b q (j+1)=some (d,rawData f s (r+1)) := by
      rw [live,e,update,h,ingest]
    rw [show j+(d+1)=j+1+d by omega,show r+(d+1)=r+1+d by omega]
    exact ih y (by omega)

theorem startAt (p : CTS.Program) (f : Nat → Pair) (b q : Nat) :
    live p f b q q=some (0,rawData f b q) := by
  simpa only [Nat.zero_add] using
    (waitFor (p:=p) (f:=f) (b:=b) (q:=q) (j:=0) (r:=0) (s:=b) (d:=q) rfl rfl)

theorem repeatAt (e : live p f b q j=some (0,u)) (h : reply p u=some d)
    (a : 0<d) : live p f b q (j+d)=some (0,rawData f (b+j) d) := by
  cases d with
  | zero => contradiction
  | succ d =>
    have y : live p f b q (j+1)=some (d,rawData f (b+j) 1) := by
      rw [live,e,update,h]
      rfl
    rw [show j+(d+1)=j+1+d by omega]
    simpa only [Nat.add_comm 1 d] using waitFor y (by omega)

theorem endAt (e : live p f b q j=some (0,u)) (h : reply p u=none) :
    pulse p f b q j := by
  rw [pulse,live,e,update,h]
  simp

theorem silent (e : live p f b q j=none) (a : j≤i) :
    live p f b q i=none := by
  induction a with
  | refl => exact e
  | step _ ih => rw [live,ih,update]

theorem earlier (e : live p f b q i≠none) (h : pulse p f b q j) : i≤j :=
  Nat.le_of_not_gt fun g => e (silent h.2 g)

theorem once (e : pulse p f b q i) (h : pulse p f b q j) : i=j :=
  Nat.le_antisymm (earlier e.1 h) (earlier h.1 e)

end Rule30.TrackLyric.West.Probe.Stretch
