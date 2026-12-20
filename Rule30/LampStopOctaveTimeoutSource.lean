import Rule30.LampStopOctaveTimeoutProgram

/-!
A complete source, conditional program and all-time stationary alarm.
Only the eastern query and payload rows depend on the query data.
All widths, deadlines and western initialization are set by the finite
program. No first-query index or bound on that index is needed.
-/
namespace Rule30.LampStop.Octave.Timeout.Source
open HiddenFollow.Phase hiding elapsed distance
open HiddenFollow.Pair (Bits)
open Grid.Revisit.PhaseCounter
open Fork.Fetch (Job records space charge value Signal Idle)
open HiddenTile.Restart (under Past)
open HiddenTile.Register (detector)
open Ruler (frame)

def clock (u : List Job) := 24+13*u.length
def time (u : List Job) := 11826+9180*records u+871*u.length
def total (u : List Job) (v : List Stage) := time u+duration v
def line (u : List Job) (v : List Stage) := origin (total u v) v
def inlet (u : List Job) (v : List Stage) := line u v-↑(time u)
def loader (u : List Job) (v : List Stage) :=
  under (Dock.tone (clock u)) (line u v) (time u) (program (total u v) v)
def row (q w : Bits) (u : List Job) (v : List Stage) :=
  Fork.Fetch.install (inlet u v) (loader u v) q w u
def initial (k : Nat) (d : Bool) (u : List Job) : Count :=
  ⟨270*k+charge d u,value d u⟩

variable {q w : Bits} {u : List Job} {v : List Stage} {k : Nat}

theorem loaded (h : ∀i,i<time u → Border (frame (row q w u v) i) (inlet u v) (clock u+i)) :
    ∀i,i<line u v → run (row q w u v) (time u) i=program (total u v) v i :=
  Dock.restore (p:=clock u) (Fork.Fetch.west _ _ _ _ _) h

theorem delivered (h : Delay.Latch.First q k) (w : Bits) (u : List Job) (v : List Stage) :
    Signal (row q w u v) (inlet u v) (clock u)
      (time u+34*(initial k (w k) u).excess) (initial k (w k) u).bit := by
  have a := Fork.Fetch.deliver (inlet u v) (loader u v) w u h
  rw [show 11826+9180*(k+records u)+871*u.length+34*charge (w k) u=
    time u+34*(initial k (w k) u).excess by simp only [time,initial];omega] at a
  exact a

theorem armed (h : Delay.Latch.First q k) (w : Bits) (u : List Job) (v : List Stage) :
    At (run (row q w u v) (time u)) (line u v) (initial k (w k) u) ∧
    ∀i,i<line u v → run (row q w u v) (time u) i=program (total u v) v i := by
  have a := delivered h w u v
  have c := align a
  rw [Signal,Nat.add_assoc] at a
  have e := Wheel.move a c
  rw [inlet,Int.sub_add_cancel] at e
  exact ⟨e,loaded (fun i l => a.1 i (by omega))⟩

theorem alarm (h : Delay.Latch.First q k) (w : Bits) (u : List Job) (v : List Stage) (t : Nat) :
    detector.fires (run (row q w u v) t) ↔
      t=Dock.date (total u v) ∧ (execute (initial k (w k) u) v).accept=true := by
  obtain ⟨a,e⟩ := armed h w u v
  exact detect (x:=row q w u v) (v:=v) rfl e a t

theorem idle (h : ∀i,q i=false) (w : Bits) (u : List Job) (v : List Stage) (t : Nat) :
    Border (frame (row q w u v) t) (inlet u v) (clock u+t) := by
  have z := (Fork.Fetch.mounted (inlet u v) (loader u v) q w u).idle (t:=t+1)
    (fun i _ => Fork.absent _ _ _ h i)
  rw [show Fork.Fetch.source (inlet u v) u-↑(space u)=inlet u v by unfold Fork.Fetch.source;omega] at z
  exact z t (by omega)

theorem missing (h : ∀i,q i=false) (w : Bits) (u : List Job) (v : List Stage) :
    Idle (run (row q w u v) (time u)) (line u v) 18 34 := by
  intro i l
  have e : (clock u+time u)%34=18%34 := by unfold time clock;omega
  obtain ⟨a,b,c⟩ := (idle h w u v (time u+i)).rephase (q:=18+i) (by omega)
  refine ⟨a,?_,c⟩
  intro r m
  have z := b r m
  rwa [inlet,frame,run_add,
    show line u v-↑(time u)+↑r+↑(time u+i:Nat)=line u v+↑r+↑i by omega] at z

/-- No request is distinguishable from a positive initial counter at
the timeout, whether or not the source has any pending jobs. -/
theorem absent (h : ∀i,q i=false) (w : Bits) (u : List Job) (v : List Stage) (t : Nat) :
    detector.fires (run (row q w u v) t) ↔
      t=Dock.date (total u v) ∧ (execute ⟨1,false⟩ v).accept=true := by
  have z := missing h w u v
  have g := loaded (fun i _ => idle h w u v i)
  cases v with
  | nil =>
    have s : line u []=Dock.port (time u) := by simp [line,total,origin,duration,distance]
    rw [s] at g z
    rw [show total u []=time u by rfl] at g ⊢
    have eq := Sentry.reached (x:=row q w u []) (k:=0) (d:=time u) (Nat.zero_le _) g t
    obtain ⟨b,c,e⟩ := (z 0 (by decide)).small
    have m := c 0 (by decide)
    rw [Ruler.origin,Int.natCast_zero,Int.add_zero] at m
    have f : b.val.testBit 0=true :=
      (by decide : ∀b : Fin 4,eff b.val=pair 18 → b.val.testBit 0=true) b e
    simpa [m,f,execute,Count.accept] using eq
  | cons a v =>
    unfold program at g
    obtain ⟨r,b⟩ := Stage.absent (a:=a) g z
    rw [←run_add,show line u (a::v)-a.distance=origin (total u (a::v)) v by
      unfold line origin;rw [distance];omega] at r b
    rw [show origin (total u (a::v)) (a::v)-a.distance=origin (total u (a::v)) v by
      unfold origin;rw [distance];omega] at b
    exact detect (v:=v) (x:=row q w u (a::v)) (by rw [total,duration];omega) b r t

theorem west (q w : Bits) (u : List Job) (v : List Stage) (i : Int) (l : i<inlet u v) :
    row q w u v i=loader u v i :=
  Fork.Fetch.west _ _ _ _ _ _ l

theorem exterior (q w : Bits) (u : List Job) (v : List Stage) :
    Past (row q w u v) (limit (total u v) v-4*↑(time u)) := by
  have l : limit (total u v) v≤line u v := by
    have d : 0≤distance v+4*↑(duration v) := by
      induction v with
      | nil => simp [distance,duration]
      | cons b v ih =>
        rw [distance,duration,Stage.distance]
        omega
    unfold line origin limit HiddenTile.Restart.base Dock.port HiddenTile.Turn.origin
      HiddenTile.Turn.port HiddenTile.Buffer.center
    omega
  have p := (Timeout.exterior (total u v) v).underneath l (Dock.tone (clock u)) (time u)
  intro i e
  rw [west _ _ _ _ _ (by unfold inlet;omega)]
  exact p i e

theorem east (q w : Bits) (u : List Job) (v : List Stage) (n : Nat)
    (h : ∀i,n≤i → q i=false ∧ w i=false) (r : Int)
    (l : Fork.home (Fork.Fetch.source (inlet u v) u) (n+1)≤r) :
    row q w u v r=(Fork.record false).testBit
      ((r-(Fork.Fetch.source (inlet u v) u+3159)).toNat%12226) :=
  Fork.Fetch.east _ _ _ _ _ n h r l

end Rule30.LampStop.Octave.Timeout.Source
