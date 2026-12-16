import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectClock

/-! The accelerated calibration installs the actual stationary
01 detector on finite patches with the same exteriors. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square (stride power base curve vector gate labels surcharge packet Gate weight copies corner)
open Four (source)
open TrackReturn (bisect finds)
open Rotor.Front.Pair.Compass.Queue.Station (armed probe due guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false

def code (n : Nat) : Encoding :=
  Watched.Control.FeedRail.encoding
    (fun _ => (probe (tick n)).origin [])
    (fun _ => (probe (tick n)).length [])
    (fun w => (probe (tick n)).control [] (Station.data w (k n)))
    (fun w => Station.data w (k n))

def raw (n : Nat) (w : Word) (x y : Bool) := Station.data (input n w x y) (k n)
def installed (n : Nat) (w : Word) (x y : Bool) :=
  Station.install (input n w x y) (k n) (tick n)
def site (n : Nat) := Rotor.Front.Pair.Compass.Queue.Station.start (tick n)+(tick n : Int)
def pos (n t : Nat) := Rotor.Front.Pair.Compass.Queue.Station.start (tick n)+(t : Int)
def view (n : Nat) (w : Word) (x y : Bool) :=
  Station.view (input n w x y) (k n) (tick n)

variable {n : Nat} {w : Word} (l : w∈packets n) (x y : Bool)
local notation "K" => k n
local notation "T" => tick n
local notation "Z" => installed n w x y
local notation "D" => result n x y
local notation "W" => input n w x y

theorem prepared : (code n).row W=Z := by
  have z := Watched.Control.Motion.Vault.Ray.Probe.encoded
    (fun _ => probe T) (fun _ => []) (fun w => Station.data w K) W rfl
  exact z.trans ((probe T).begins (a:=[]) (x:=raw n w x y) rfl)

theorem shared (u : Word) (v z : Bool) (i : Int) (h : i<site n) :
    run Z T i=run (installed n u v z) T i :=
  Rotor.Front.Pair.Compass.Queue.Station.neutral T (raw n w x y) (raw n u v z) i h

theorem onRay (t : Nat) : run Z t (pos n t)=ray (board W) (K+1) t := by
  rw [installed,pos,show Rotor.Front.Pair.Compass.Queue.Station.start T+↑t=Station.cutAt K+↑t+Station.shiftBy K T
    by unfold Station.shiftBy;omega]
  exact Station.retained _ _ _ _ _ (Int.le_refl _)

private theorem reversed {k : Nat} (h : k%2=1) (u : Nat) (v : Bool)
    (e : run (armed k u) k (Rotor.Front.Pair.Compass.Queue.Station.start k+↑k)=v) : Report (armed k u) (due k) (!v) := by
  have z := guarded k u
  rw [Station.response h,e] at z
  exact z

def edited : Row := fun i => if i=site n then !run Z T i else run Z T i

private theorem forward {k : Nat} (h : k%2=1) (u : Nat) :
    Watched.alarm.eventually (run (armed k u) k) ↔ run (armed k u) k (Rotor.Front.Pair.Compass.Queue.Station.start k+↑k)=false := by
  have e := guarded k u
  rw [Station.response h] at e
  cases t : run (armed k u) k (Rotor.Front.Pair.Compass.Queue.Station.start k+↑k) <;> rw [t] at e
  · refine ⟨fun _ => rfl,fun _ => ⟨due k-k,?_⟩⟩
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (Rotor.Front.Pair.Compass.Queue.Station.late k))]
    exact e.1
  constructor
  · rintro ⟨v,g⟩
    exact False.elim (e ⟨k+v,by rwa [run_add]⟩)
  intro z
  contradiction

include l

theorem sample : run Z T (site n)=D :=
  (onRay x y T).trans (capture l x y)

theorem report : Report Z (due T) (!D) :=
  reversed (odd l) (raw n w x y) D (sample l x y)

theorem alarm : Watched.alarm.eventually Z ↔ D=false := by
  have e := report l x y
  cases a : D <;> rw [a] at e
  · exact ⟨fun _ => rfl,fun _ => ⟨_,e.1⟩⟩
  exact ⟨fun h => (e h).elim,fun h => by contradiction⟩

theorem correct :
    Watched.alarm.eventually ((code n).row W) ↔
      Halts CTS.next CTS.halted (CTS.initial source W) := by
  rw [prepared,alarm l]
  exact (Square.terminal _ _ _ _).symm

theorem causal : Watched.alarm.eventually (edited (n:=n) (w:=w) x y) ↔
    ¬Watched.alarm.eventually Z := by
  have d : edited (n:=n) (w:=w) x y=run (armed T (raw n w x y ^^^ 1)) T :=
    funext (fun i => (Rotor.Front.Pair.Compass.Queue.Station.change T (raw n w x y) i).symm)
  have v : run (armed T (raw n w x y)) T (Rotor.Front.Pair.Compass.Queue.Station.start T+↑T)=D := sample l x y
  rw [d,forward (odd l),Rotor.Front.Pair.Compass.Queue.Station.change,if_pos rfl,v,alarm l]
  cases D <;> simp


end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
