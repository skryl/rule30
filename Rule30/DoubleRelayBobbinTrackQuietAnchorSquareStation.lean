import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareClock

/-! Every label admits both settings of the tested input under
one and the same clock, receiver, capture time and aperture. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
open Rotor.Front.Pair.Compass.Queue.Station (armed start probe due guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false


def code (n : Nat) : Encoding :=
  Watched.Control.FeedRail.encoding
    (fun _ => (probe (contact n)).origin [])
    (fun _ => (probe (contact n)).length [])
    (fun w => (probe (contact n)).control [] (Station.data w (span n)))
    (fun w => Station.data w (span n))

def raw (n : Nat) (w : Word) (x y : Bool) := Station.data (input n w x y) (span n)
def installed (n : Nat) (w : Word) (x y : Bool) :=
  Station.install (input n w x y) (span n) (contact n)
def site (n : Nat) := start (contact n)+(contact n : Int)
def pos (n t : Nat) := start (contact n)+(t : Int)
def view (n : Nat) (w : Word) (x y : Bool) :=
  Station.view (input n w x y) (span n) (contact n)

variable {n : Nat} {w : Word} (l : w∈family n) (x y : Bool)
local notation "K" => span n
local notation "T" => contact n
local notation "Z" => installed n w x y
local notation "D" => codeBit n x y
local notation "W" => input n w x y

theorem prepared : (code n).row W=Z := by
  have z := Watched.Control.Motion.Vault.Ray.Probe.encoded
    (fun _ => probe T) (fun _ => []) (fun w => Station.data w K) W rfl
  exact z.trans ((probe T).begins (a:=[]) (x:=raw n w x y) rfl)

theorem shared (u : Word) (v z : Bool) (i : Int) (h : i<site n) :
    run Z T i=run (installed n u v z) T i :=
  Rotor.Front.Pair.Compass.Queue.Station.neutral T (raw n w x y) (raw n u v z) i h

theorem onRay (t : Nat) : run Z t (pos n t)=ray (board W) (K+1) t := by
  rw [installed,pos,show start T+↑t=Station.cutAt K+↑t+Station.shiftBy K T
    by unfold Station.shiftBy;omega]
  exact Station.retained _ _ _ _ _ (Int.le_refl _)

private theorem reversed {k : Nat} (h : k%2=1) (u : Nat) (v : Bool)
    (e : run (armed k u) k (start k+↑k)=v) : Report (armed k u) (due k) (!v) := by
  have z := guarded k u
  rw [Station.response h,e] at z
  exact z

def edited : Row := fun i => if i=site n then !run Z T i else run Z T i

private theorem forward {k : Nat} (h : k%2=1) (u : Nat) :
    Watched.alarm.eventually (run (armed k u) k) ↔ run (armed k u) k (start k+↑k)=false := by
  have e := guarded k u
  rw [Station.response h] at e
  cases t : run (armed k u) k (start k+↑k) <;> rw [t] at e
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
  exact (terminal _ _ _ _).symm

theorem causal : Watched.alarm.eventually (edited (n:=n) (w:=w) x y) ↔
    ¬Watched.alarm.eventually Z := by
  have d : edited (n:=n) (w:=w) x y=run (armed T (raw n w x y ^^^ 1)) T :=
    funext (fun i => (Rotor.Front.Pair.Compass.Queue.Station.change T (raw n w x y) i).symm)
  have v : run (armed T (raw n w x y)) T (start T+↑T)=D := sample l x y
  rw [d,forward (odd l),Rotor.Front.Pair.Compass.Queue.Station.change,if_pos rfl,v,alarm l]
  cases D <;> simp

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
