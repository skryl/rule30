import Rule30.TagRelayApexPinRetryBeam

/-! No inverse preparation. One board broadcasts to arbitrarily distant
sites. The board is independent of the packet horizon, receiver and loss.
At each such receiver the guarantee covers the chosen finite horizon. -/
namespace Rule30.TagRelay.Apex.Pin.Retry.Broadcast
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Fir (view view_run)
open ForwardLoom.Beam (cap dist)
open Recurrent (toggle)
open Wire (date receiver sender connected)

def delay (count : Nat) := dist (Wire.width count+37) 1
def site (count : Nat) : Int := ↑(delay count)+42512
def send (i : Nibble) (k : Nat) := run (receiver i) (date k) 42512
def hear (i : Nibble) (count k : Nat) :=
  run (receiver i) (delay count+date k) (site count)

theorem common (i j : Nibble) (k : Int) (h : k<0 ∨ 37<k) :
    receiver i k=receiver j k := by
  rw [receiver,receiver]
  split
  · rfl
  exact Live.same _ _ _ (by omega)

theorem clear (i : Nibble) : cap (receiver i) 37 :=
  fun _ l => if_pos l

theorem early (count k : Nat) (l : k≤5*count+4) : date k<delay count := by
  have a := ForwardLoom.Beam.length (Wire.width count+37) (r:=1) (by decide)
  have h : date k≤Wire.width count := by unfold Wire.width date tick;omega
  unfold delay
  omega

theorem transfer (i : Nibble) (count t : Nat) (k : Int)
    (h : ↑t-↑(Wire.width count)≤k) :
    run (receiver i) (delay count+t) (↑(delay count)+k)=run (receiver i) t k := by
  rw [Nat.add_comm,Int.add_comm]
  exact (clear i).send _ _ _ _ (by omega)

theorem channel (i : Nibble) (count k : Nat) (l : k≤5*count+4) :
    hear i count k=send i k := by
  apply transfer
  have h : date k≤Wire.width count := by unfold Wire.width date tick;omega
  omega

theorem sent (i : Nibble) : send i=pin (sender i) := by
  funext k
  rw [send,date,run_add,pin,sender]

theorem every (i : Nibble) (n : Nat) :
    block (send i) (n+1)=(if Live.result i then flag else data false) ∧
    (send i (5*(n+1)+4)=true ↔ Live.Halts i) := by
  have a := train (connected i) n
  rw [sent,a.2]
  exact ⟨a.1,Live.correct _⟩

theorem payload (i : Nibble) (count n : Nat) (l : n≤count) :
    block (hear i count) n=block (send i) n ∧
    hear i count (5*n+4)=send i (5*n+4) := by
  rw [block,block,channel _ _ _ (by omega),channel _ _ _ (by omega),
    channel _ _ _ (by omega),channel _ _ _ (by omega),channel _ _ _ (by omega)]
  exact ⟨rfl,rfl⟩

theorem reject (i : Nibble) (count : Nat) :
    block (hear i count) 0=data (Live.result i) ∧ hear i count 4=false := by
  have a := payload i count 0 (by omega)
  rw [a.1,a.2,sent]
  exact ordinary (connected i)

theorem accepts (i : Nibble) (count n : Nat) (l : n<count) :
    block (hear i count) (n+1)=(if Live.result i then flag else data false) ∧
    (hear i count (5*(n+1)+4)=true ↔ Live.Halts i) := by
  have a := payload i count (n+1) l
  rw [a.1,a.2]
  exact every i n

def arrival (count n : Nat) := delay count+date (high n)
def drop (i : Nibble) (count n : Nat) :=
  toggle (run (receiver i) (arrival count n)) (site count)

theorem single (i : Nibble) (count n : Nat) (j : Int) :
    drop i count n j≠run (receiver i) (arrival count n) j ↔ j=site count :=
  Recurrent.toggle_one _ _ _

/-- Apply the one-cell change to the actual arriving packet. It has
exactly the same effect as at the local station throughout its cone. -/
theorem through (i : Nibble) (count n t : Nat)
    (l : date (high n)+t≤Wire.width count) :
    run (drop i count n) t (site count)=run (lost (sender i) n) t 42512 := by
  have a : run (drop i count n) t (site count)=
      run (view (drop i count n) ↑(delay count)) t 42512 := by
    rw [view_run,view,site]
  rw [a]
  apply light_cone
  intro k e _
  rw [view,drop,lost,toggle,toggle,arrival,site,
    transfer _ _ _ _ (by omega),sender,←run_add]
  simp only [Int.add_right_inj,date]

variable {i : Nibble}

theorem real_loss (g : Live.Halts i) (count n : Nat) (l : n<count) :
    date (high n)<delay count ∧
    send i (high n)=true ∧ hear i count (high n)=true ∧
    drop i count n (site count)=false := by
  have h := connected i
  rw [(Live.correct i).mpr g] at h
  have z : high n≤5*count+4 := by unfold high;omega
  have u : send i (high n)=true := by rw [sent];exact genuine h n
  have v : hear i count (high n)=true := (channel i _ _ z).trans u
  refine ⟨early _ _ z,u,v,?_⟩
  rw [drop,toggle,if_pos rfl]
  exact congrArg Bool.not v

/-- After a single lost high, ordinary Rule 30 supplies all later
decisions through the horizon. Failure occurs exactly at r=0. -/
theorem recovered (g : Live.Halts i) (count n r : Nat) (l : n+r<count) :
    run (drop i count n) (541959*(5*r+3)) (site count)=true ↔ r≠0 := by
  have h := connected i
  rw [(Live.correct i).mpr g] at h
  rw [through _ _ _ _ (by unfold Wire.width date high tick;omega),decision h]

/-- Each succeeding copy was already sent before the first read.
It is still observed at the receiver even with the earlier loss. -/
theorem already_sent (g : Live.Halts i) (count n r : Nat) (l : n+r+1<count) :
    let column := fun k => run (drop i count n) (541959*k) (site count)
    date (5*(n+r+2)+3)<delay count ∧
    block (send i) (n+r+2)=flag ∧
    (column (5*r+4),column (5*r+5),column (5*r+6),column (5*r+7))=flag := by
  have h := connected i
  have s := (every i (n+r+1)).1
  rw [(Live.correct i).mpr g] at h s
  refine ⟨early _ _ (by omega),s,?_⟩
  dsimp only
  rw [through _ _ _ _ (by unfold Wire.width date high tick;omega),
      through _ _ _ _ (by unfold Wire.width date high tick;omega),
      through _ _ _ _ (by unfold Wire.width date high tick;omega),
      through _ _ _ _ (by unfold Wire.width date high tick;omega)]
  exact next_packet h _ _

end Rule30.TagRelay.Apex.Pin.Retry.Broadcast
