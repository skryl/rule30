import Rule30.TagRelayApexLampErase

/-! One right-blank source broadcasts to an unbounded family of fixed
receivers. The same delay estimate holds when the last tag append is
changed in flight. Nothing about the initial board depends on the
listener, number of retries or erased payload bits. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Beam
open HiddenTile.Fir (view view_run)
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span)
open ForwardLoom.Beam (cap dist)
open Line (Sender Link)
set_option Elab.async false

def board (i : Nibble) : Row := fun k => if 37<k then false else Live.board i k

theorem ready (i : Nibble) : Ready (board i) Live.west i := by
  constructor
  · intro k l
    rw [board,if_neg (by omega)]
    exact (Live.supplied i).base _ l
  intro r l
  have a : r<span i := l
  have s : span i≤38 := by decide +revert +kernel
  rw [board,if_neg (by omega)]
  exact (Live.supplied i).word _ l

theorem common (i j : Nibble) (k : Int) (h : k<0 ∨ 37<k) : board i k=board j k := by
  rw [board,board]
  split
  · rfl
  exact Live.same _ _ _ (by omega)

theorem clear (i : Nibble) : cap (board i) 42 := fun _ h => if_pos (by omega)

theorem normal (i : Nibble) : Sender (run (board i)) (Retry.Live.result i) where
  guarded := ⟨Live.turnAt i,Live.entered (ready i),Live.guarded i⟩
  clear := (clear i).later
  live := run_add _ _

def changed := Live.cut (board 3)

theorem branch : Sender changed true := by
  constructor
  · have a : changed 120972=run (Retry.Live.edit (board 3)) 17080 :=
      Live.resume _ 17080
    rw [a]
    exact ⟨11,(Live.gate (ready 3)).2,by decide,by decide +kernel⟩
  · intro t
    by_cases l : t<103892
    · rw [changed,Live.cut,if_pos l]
      exact (clear _).later _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    have h : cap (Retry.Live.edit (board 3)) (42+↑(103892:Nat)) := by
      intro k p
      rw [Retry.Live.edit,Recurrent.toggle,if_neg (by omega)]
      exact (clear _).later _ _ p
    rw [changed,Live.resume,show (42:Int)+↑(103892+j:Nat)=42+↑(103892:Nat)+↑j by omega]
    exact h.later _
  intro t
  rw [changed,show 120972=103892+17080 by decide,Nat.add_assoc,
      Live.resume,Live.resume,run_add]

def distance (w : Nat) := dist (w+32) 1
def remote (r : Nat → Row) (w : Nat) := fun t => view (r t) ↑(distance w)

theorem far (w : Nat) : w+43<distance w :=
  ForwardLoom.Beam.length (w+32) (r:=1) (by decide)

variable {r : Nat → Row} {b : Bool}

theorem link (s : Sender r b) (w : Nat) :
    Link r (remote r w) (distance w) w := by
  constructor
  · intro t j h
    rw [remote,view]
    exact s.clear _ _ (by omega)
  · intro t l _ j h
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [remote,view,show distance w+(120972+u)=120972+(u+distance w) by omega,
        s.live,s.live,Int.add_comm]
    exact (s.clear 120972).send (w+32) 1 u j (by omega)
  intro t
  have q : distance w+662650=120972+(distance w+541678) := by omega
  rw [remote,remote,q,Nat.add_assoc,s.live,s.live,run_add,view_run]

/-- Last requested copy is indexed from zero. All alarm windows
through that onset fit, including every dense lookahead sample. -/
def width (last : Nat) := Live.showAt last+147852
def delay (last : Nat) := distance (width last)
def site (last : Nat) : Int := ↑(delay last)+42512
def sensorAt (last : Nat) : Int := ↑(delay last)-884
def station (r : Nat → Row) (last : Nat) := remote r (width last)

theorem listen (s : Sender r b) (last : Nat) :
    Link r (station r last) (delay last) (width last) := link s _

theorem stored (last k : Nat) (l : k≤last) :
    Live.callAt (5*k+8)≤width last ∧ Live.erasedAt k≤width last ∧
    width last<delay last := by
  have a := far (width last)
  refine ⟨?_,?_,by unfold delay;omega⟩
  · rw [width,Live.formula]
    unfold Live.callAt Retry.tick
    omega
  rw [width,Live.formula,Live.time]
  omega

theorem site_at (r : Nat → Row) (last t : Nat) :
    station r last t 42512=r t (site last) ∧
    station r last t sensor=r t (sensorAt last) := ⟨rfl,rfl⟩

end Rule30.TagRelay.Apex.Pin.Lamp.Beam
