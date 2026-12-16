import Rule30.TagRelayApexPinRetryTag
import Rule30.ForwardLoomBeamDelay

/-! A distant receiver on the same orbit. All requested source
packets and their check bits leave before the receiver starts.
An erasure at the receiver does not change any of these emissions. -/
namespace Rule30.TagRelay.Apex.Pin.Retry.Wire
open ForwardLoom.Beam (space dist Time cap)
open HiddenTile.Fir (view view_run)
open HiddenTile.Holly.Home.Sixteen (span Nibble Ready)
open Recurrent (toggle)

/-- Give the source a blank right tail. The western program is common. -/
def receiver (b : Nibble) : Row := fun k => if 37<k then false else Live.board b k

theorem ready (b : Nibble) : Ready (receiver b) Live.west b := by
  constructor
  · intro k l
    rw [receiver,if_neg (by omega)]
    exact (Live.supplied b).base _ l
  intro r l
  have a : r<span b := l
  have s : span b≤38 := by decide +revert +kernel
  rw [receiver,if_neg (by omega)]
  exact (Live.supplied b).word _ l

theorem blank (b : Nibble) : ForwardLoom.Beam.Bounded (view (receiver b) 32) := by
  intro k l
  rw [view,receiver,if_pos (by omega)]

def sender (b : Nibble) := run (receiver b) 645958

theorem connected (b : Nibble) : Prepared (sender b) (Live.result b) :=
  Live.connected (ready b)

def date (i : Nat) := 645958+tick i
def width (count : Nat) := date (5*count+4)
def delay (count : Nat) := dist (width count) 1
def origin (count : Nat) : Int := 42512-↑(delay count)

def seed (count : Nat) (b : Nibble) : Row :=
  view (ForwardLoom.Beam.source (view (receiver b) 32) (width count) 1) (-32)

def send (count : Nat) (b : Nibble) (i : Nat) :=
  run (seed count b) (date i) (origin count)
def hear (count : Nat) (b : Nibble) (i : Nat) :=
  run (seed count b) (delay count+date i) 42512

theorem arrives (count : Nat) (b : Nibble) :
    run (seed count b) (delay count)=receiver b := by
  funext j
  rw [seed,delay,view_run,(ForwardLoom.Beam.arrives (blank b) _ _).1,view,view]
  congr 1
  omega

theorem distant (count : Nat) : width count < delay count := by
  have a := ForwardLoom.Beam.length (width count) (r:=1) (by decide)
  unfold delay
  omega

theorem early (count i : Nat) (l : i≤5*count+4) :
    date i<delay count := by
  apply Nat.lt_of_le_of_lt _ (distant count)
  unfold width date tick
  omega

/-- This compares actual sites of the same initial row. No later
packet or acknowledgment enters the initial data as a parameter. -/
theorem sent (count : Nat) (b : Nibble) (t : Nat) (l : t≤width count) :
    run (seed count b) t (origin count)=run (receiver b) t 42512 := by
  have h := ForwardLoom.Beam.transfer (blank b) (w:=width count)
    (p:=1) (r:=1) (j:=42480) (t:=t) (by decide) (by omega)
  have z : Time (width count) 1 1=0 := by
    simp [Time,dist]
  rw [ForwardLoom.Beam.copy,z,Nat.zero_add,ForwardLoom.Beam.loc,view_run,view] at h
  rw [seed,view_run,view,origin,delay,
    show (-32:Int)+(42512-↑(dist (width count) 1))=42480-↑(dist (width count) 1) by omega]
  exact h

theorem received (count : Nat) (b : Nibble) :
    hear count b=pin (sender b) := by
  funext i
  rw [hear,run_add,arrives,pin,date,run_add,sender]

theorem channel (count : Nat) (b : Nibble) (i : Nat) (l : i≤5*count+4) :
    send count b i=hear count b i := by
  rw [send,received,pin,sender,←run_add]
  apply sent
  unfold width date tick
  omega

theorem block_at (count : Nat) (b : Nibble) (n : Nat) (l : n≤count) :
    block (send count b) n=block (hear count b) n ∧
    send count b (5*n+4)=hear count b (5*n+4) := by
  rw [block,block,channel _ _ _ (by omega),channel _ _ _ (by omega),
    channel _ _ _ (by omega),channel _ _ _ (by omega),channel _ _ _ (by omega)]
  exact ⟨rfl,rfl⟩

theorem data_at (count : Nat) (b : Nibble) :
    block (send count b) 0=data (Live.result b) ∧ send count b 4=false := by
  have a := block_at count b 0 (by omega)
  rw [a.1,a.2,received]
  exact ordinary (connected b)

theorem trains (count : Nat) (b : Nibble) (n : Nat) (l : n<count) :
    block (send count b) (n+1)=(if Live.result b then flag else data false) ∧
    send count b (5*(n+1)+4)=Live.result b := by
  have a := block_at count b (n+1) l
  rw [a.1,a.2,received]
  exact train (connected b) _

theorem infinite (count : Nat) (b : Nibble) (n : Nat) :
    block (hear count b) (n+1)=(if Live.result b then flag else data false) ∧
    hear count b (5*(n+1)+4)=Live.result b := by
  rw [received]
  exact train (connected b) _

theorem detects (count : Nat) (b : Nibble) (n : Nat) :
    hear count b (5*(n+1)+4)=true ↔ Live.Halts b := by
  rw [(infinite count b n).2,Live.correct]

def flight (count n : Nat) := delay count+date (high n)
def drop (b : Nibble) (count n : Nat) := toggle (run (seed count b) (flight count n)) 42512

theorem dropped (b : Nibble) (count n : Nat) : drop b count n=lost (sender b) n := by
  rw [drop,flight,run_add,arrives,lost,date,run_add,sender]

/-- The selected high bit leaves before the receiver starts. On arrival
it is still high. Change exactly this received bit to a low. -/
theorem real_loss {b : Nibble} (g : Live.Halts b) (count n : Nat) (l : n<count) :
    date (high n)<delay count ∧
    run (seed count b) (date (high n)) (origin count)=true ∧
    run (seed count b) (flight count n) 42512=true ∧
    drop b count n 42512=false ∧
    ∀j,drop b count n j≠run (seed count b) (flight count n) j ↔ j=42512 := by
  have p := connected b
  rw [(Live.correct b).mpr g] at p
  have a : high n≤5*count+4 := by unfold high;omega
  refine ⟨early _ _ a,?_,?_,?_,fun j => Recurrent.toggle_one _ _ _⟩
  · change send count b (high n)=true
    rw [channel _ _ _ a,received]
    exact genuine p n
  · rw [flight,run_add,arrives,date,run_add]
    exact genuine p n
  rw [dropped,erased p]

/-- The damaged copy is rejected, then every later copy is received.
For r>0 with n+r<count, the corresponding later packet had already
been sent before the sole loss. -/
theorem recovered {b : Nibble} (g : Live.Halts b) (count n r : Nat) :
    run (drop b count n) (541959*(5*r+3)) 42512=true ↔ r≠0 := by
  have p := connected b
  rw [(Live.correct b).mpr g] at p
  rw [dropped,decision p]

def later (b : Nibble) (count n r : Nat) : Packet :=
  let column := fun i => run (drop b count n) (541959*i) 42512
  (column (5*r+4),column (5*r+5),column (5*r+6),column (5*r+7))

theorem retry_packet {b : Nibble} (g : Live.Halts b) (count n r : Nat) : later b count n r=flag := by
  rw [later,dropped]
  have p := connected b
  rw [(Live.correct b).mpr g] at p
  exact next_packet p _ _

theorem already_sent {b : Nibble} (g : Live.Halts b) (count n r : Nat) (l : n+r+1<count) :
    date (5*(n+r+2)+3)<delay count ∧
    block (send count b) (n+r+2)=later b count n r ∧
    later b count n r=flag := by
  refine ⟨early _ _ (by omega),?_,retry_packet g _ _ _⟩
  rw [retry_packet g]
  have t := (trains count b (n+r+1) l).1
  rw [if_pos ((Live.correct b).mpr g)] at t
  exact t

end Rule30.TagRelay.Apex.Pin.Retry.Wire
