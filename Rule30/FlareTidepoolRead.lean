import Rule30.FlareTidepoolInstall

/-! One receiver installation reads one selected tick of a stationary
column. It preserves that column's entire history through the contact,
as well as the input cone farther east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a i : Int} {b : Bool} {t u n m k : Nat}
open DoubleRelay.Bobbin.Track

theorem preserved (x : Row) (l : Opens t) (u : Nat) (i : Int)
    (g : 6-↑t≤i-↑u) :
    run (install t x) u (i+Pin.shift t 6)=run (input x) u i := by
  rw [constructed x l]
  exact Pin.original _ _ _ _ _ g

theorem stationary (x : Row) (l : Opens t) (u : Nat) (e : u≤t) :
    run (install t x) u (Pin.place t)=sample x u := by
  have g := preserved x l u 6 (by omega)
  rwa [show 6+Pin.shift t 6=Pin.place t by unfold Pin.shift;omega] at g

theorem detects (x : Row) (l : Opens t) :
    Column.detects (install t x) ↔ sample x t=true := by
  rw [constructed x l]
  exact Pin.detects _ _ _

theorem changed (x : Row) (l : Opens t) :
    Column.detects (Quiet.Beam.veto (install t x) t (Pin.place t)) ↔ sample x t=false := by
  rw [constructed x l,Pin.flipped,Pin.detects,sample]
  simp

theorem heard (x : Row) (l : Opens t) (u : Nat) :
    Column.Heartbeat.breaks (install t x) u ↔ sample x t=true ∧ Pin.due t=u := by
  rw [constructed x l]
  exact Pin.heard _ _ _ _

theorem hit (l : Opens t) (e : sample x t=true) :
    Column.initialPair (install t x) (Pin.due t-1) ∧
    Column.Heartbeat.breaks (install t x) (Pin.due t) := by
  rw [constructed x l]
  exact Pin.hit e

theorem ready (x : Row) (l : Opens t) : Armed (install t x) (site 0) := by
  rw [constructed x l]
  exact (Pin.ready _).ready (Pin.cover ..)

theorem forever (l : Opens t) (e : sample x t=false) (u : Nat) :
    run (install t x) u 2=Column.Heartbeat.high 0 u :=
  Column.Heartbeat.forever (ready x l)
    (mt (Column.equivalence (ready x l)).mpr (mt (detects x l).mp (by simp [e]))) u

theorem before (x : Row) (l : Opens t) (u : Nat) (e : u<Pin.due t) :
    run (install t x) u 2=Column.Heartbeat.high 0 u := by
  cases b : sample x t
  · exact forever l b u
  have f := ((Column.time (ready x l)).mp (hit l b).1)
  rw [show Pin.due t-1+2=Pin.due t+1 by unfold Pin.due Pin.place;omega] at f
  exact (Column.Heartbeat.clock (ready x l) f).2.1 _ e

theorem high (t : Nat) : Column.Heartbeat.high 0 (Pin.due t)=true := by
  have g := (Column.Heartbeat.phase 0 ((Pin.due t-17)/11)).2
  rwa [show 11*((Pin.due t-17)/11)+flightTime 0-1=Pin.due t by
    unfold Pin.due Pin.place flightTime;omega] at g

theorem read (x : Row) (l : Opens t) : run (install t x) (Pin.due t) 2=(!sample x t) := by
  cases g : sample x t
  · exact (forever l g _).trans (high t)
  exact (hit l g).2.1.2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
