import Rule30.TrackLyricWestHead

/-! Multiplex the empty and head probes on one predetermined path.
One register contains only the next reading date. Its residue modulo
the fixed strobe period selects the kind of observation. A western
edge high ends the computation, while a head test selects the next
delay. No previous column or source configuration is stored. -/
namespace Rule30.TrackLyric.West.Clock
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
open Empty (edgeAge liveStart produces expanded tailAt)
open Digits (index lane atHead)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1050

def check (p : CTS.Program) (r : Nat) : Bool := decide (r%period p=1)
def path (p : CTS.Program) (r : Nat) : Int :=
  if check p r then (↑(r-1):Int)-2*↑(edgeAge p (Empty.width ((r-1)/period p)))-1
  else lane p r
def raw (p : CTS.Program) (x : Row) (r : Nat) := run x r (path p r)
def alarm (p : CTS.Program) (r : Nat) (b : Bool) := check p r && b

def waitTime (p : CTS.Program) (k n : Nat) (b : Bool) :=
  if b then 2*8^k else 8^n*Queue.body (Queue.production p (3*k) true)

def targetTime (p : CTS.Program) (r : Nat) (b : Bool) :=
  let k := Digits.index p r-1
  let s := r-period p*8^k
  r+period p*waitTime p k (Empty.width (s/period p)) b+1

def next (p : CTS.Program) (r : Nat) (b : Bool) : Nat :=
  if check p r then atHead p (r-1) else targetTime p r b

variable {p : CTS.Program} {w v : Word} {k t r : Nat} {a : Bool}

theorem minimum (p : CTS.Program) : 1<period p := by
  have h : 0<(Queue.panel p).e.period := (Queue.panel p).e.active
  change 1<(Queue.panel p).e.period*16
  omega

theorem sync (o : opening p w k t) : t%period p=0 := by
  have h := o.full.2.2.2
  change t+period p*_=period p*_ at h
  have m := congrArg (·%period p) h
  dsimp only at m
  rw [Nat.add_mul_mod_self_left,Nat.mul_mod_right] at m
  exact m

theorem westCheck (o : opening p w k t) : check p (t+1)=true := by
  unfold check
  rw [Nat.add_mod,sync o,Nat.zero_add,Nat.mod_eq_of_lt (minimum p),
    Nat.mod_eq_of_lt (minimum p)]
  rfl

theorem headCheck (o : opening p w k t) : check p (atHead p t)=false := by
  unfold check atHead
  rw [Nat.add_mul_mod_self_left,sync o]
  rfl

theorem reading (o : opening p w k t) (m : expanded p w k) (z : w≠[]) :
    raw p ((Queue.code p).row w) (t+1)=true ↔ line p w k=[] := by
  have d := (measured o).1
  have c := (Empty.genuine o m z).1
  rw [raw,path,westCheck o,if_pos rfl,Nat.add_sub_cancel,c]
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    have e : Queue.stamp p w+t<edgeAge p (k+(line p w k).length) := by
      rw [d,edgeAge]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Empty.strict k g) (positive p)) _
    rw [(west p w (t+1)).2 _ (by unfold Queue.start;omega)] at h
    contradiction
  intro h
  have e : Queue.stamp p w+t=edgeAge p (k+(line p w k).length) := by
    rw [d,h,edgeAge,scale];simp [Queue.body]
  rw [show (↑t:Int)-2*↑(edgeAge p (k+(line p w k).length))-1=Queue.start p w-↑(t+1:Nat)
    by unfold Queue.start;omega]
  exact (west p w (t+1)).1

theorem branch (o : opening p w k t) (e : line p w k=a::v) :
    raw p ((Queue.code p).row w) (atHead p t)=(!a) := by
  rw [raw,path,headCheck o,if_neg (by decide)]
  have h := Digits.head o
  rw [e] at h
  cases a
  · simp at h
    exact h
  exact h.mpr rfl

theorem cost (p : CTS.Program) (k : Nat) (a : Bool) (v : Word) :
    Queue.cost p (3*k) a v=
      8^k+waitTime p k (k+(a::v).length) (!a) := by
  rw [Queue.cost,Queue.skip,Queue.limit,
    show 3*k+3+3*v.length=3*(k+(a::v).length) by simp;omega,
    Nat.pow_mul,Nat.pow_mul,waitTime]
  cases a
  · rw [Nat.pow_succ 2 (3*k),Nat.pow_mul 2 3 k,show (2:Nat)^3=8 by rfl]
    simp [Queue.production,Queue.body]
    omega
  rfl

theorem advance (o : opening p w k t) (e : line p w k=a::v) :
    opening p w (k+1) (t+period p*Queue.cost p (3*k) a v) := by
  have r := o.arrival
  rw [←line,e] at r
  have ei : Queue.Event p.size (Queue.data p).length
      (Ruler.frame ((Queue.code p).row w) t) false (Queue.cost p (3*k) a v) := by
    rw [r];exact (Queue.step ..).mpr ⟨rfl,rfl⟩
  have z := Contact.Open.next o ei
  rw [Queue.ticks,r,(Queue.hardware ..).1] at z
  exact z

theorem prologue (o : opening p w k t) (b : Bool) :
    next p (t+1) b=atHead p t := by
  rw [next,westCheck o,if_pos rfl,Nat.add_sub_cancel]

theorem delay (o : opening p w k t) (m : expanded p w k) (z : w≠[])
    (e : line p w k=a::v) :
    next p (atHead p t) (raw p ((Queue.code p).row w) (atHead p t))=
      (t+period p*Queue.cost p (3*k) a v)+1 := by
  rw [next,headCheck o,if_neg (by decide),branch o e]
  unfold targetTime
  dsimp only
  rw [Digits.result o,Nat.add_sub_cancel,atHead,Digits.command o,Nat.add_sub_cancel,
    (Empty.genuine o m z).1,e,cost,Nat.mul_add,Nat.add_assoc t]

theorem later (p : CTS.Program) (r : Nat) (b : Bool) : r<next p r b := by
  rw [next]
  split
  · rw [atHead]
    have z := Nat.mul_le_mul_left (period p)
      (Nat.pow_le_pow_right (by decide : 0<8) (Nat.zero_le (Digits.index p (r-1))))
    rw [Nat.pow_zero,Nat.mul_one] at z
    have := minimum p
    omega
  unfold targetTime;dsimp only;omega

end Rule30.TrackLyric.West.Clock
