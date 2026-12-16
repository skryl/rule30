import Rule30.DoubleRelayBobbinTrackPostLocate
import Rule30.DoubleRelayBobbinTrackPostReaderReconstruct

/-! Stationary acquisition of appointments for a generic moving Reader.
The western initial data, clock search bounds and queued state are not
arguments of the observer. It uses an eastern header, the first n
signals at site 164, and the public program, input and clock scale. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

structure Feed where
  P : Nat
  d : Int
  chart : Row
  n : Nat

def feed (P : Nat) (d : Int) (east : Row) (s : Nat → Bool) (n : Nat) : Feed :=
  ⟨P,d,strip east 164 s n,n⟩

def radius (c : Clock) (i : Nat) := (164-c.tap (3*i+1)).toNat

namespace Feed
variable (a : Feed)

def Fits (c : Clock) := a.P=c.P ∧ a.d=c.d ∧ c.d≤164 ∧
    ∀j : Int,164-↑a.n<j → a.chart j=c.x j

def find (i : Nat) := scan a.chart (a.P*2^(3*i+1)) a.n
def rail (i : Nat) := (164:Int)-↑(a.find i)

def delay (i : Nat) := 2^(3*i+1)*(if a.chart (a.rail i) then 105 else 70)
    + 2^(3*i+2)*(35*(a.d-a.rail i).toNat)

def time (w : Word) (i : Nat) (v : Hands) :=
  a.P*(launch 0 w+v.elapsed+skip (3*i) false+a.delay i)

def head (w : Word) (i : Nat) (v : Hands) :=
  let t := a.time w i v
  run a.chart t (a.rail i+↑t)

def hands (p : CTS.Program) (w : Word) : Nat → Hands
  | 0 => ⟨0,3*w.length⟩
  | i+1 =>
    let v := hands p w i
    Walker.advance p i v (a.head w i v)

def report (p : CTS.Program) (w : Word) (i : Nat) : Option (Nat × Int) :=
  if a.find i<a.n then
    let t := a.time w i (a.hands p w i)
    some (t,a.rail i+↑t)
  else none

variable {a} {c : Clock} (f : a.Fits c) {i n : Nat}
include f

theorem position (i : Nat) : c.tap (3*i+1)=164-↑(radius c i) := by
  have z := f.2.2.1
  unfold radius Clock.tap;omega

theorem index (i : Nat) : a.find i=min (radius c i) a.n := by
  have m := c.change (3*i+1)
  rw [position f] at m
  rw [find,f.1]
  exact scan_exact m (fun j l=>(f.2.2.2 j l).symm)

theorem identified (l : radius c i<a.n) : a.rail i=c.tap (3*i+1) := by
  rw [rail,index f,Nat.min_eq_left (Nat.le_of_lt l),←position f]

theorem same (l : radius c i<a.n) : ∀j≥c.tap (3*i+1),a.chart j=c.x j := by
  rw [position f]
  exact fun _ _=>f.2.2.2 _ (by omega)

theorem alignment (l : radius c i<a.n) : a.delay i=Resume.wait c (3*i) := by
  have e : (c.d-c.tap (3*i+1)).toNat=c.distance (3*i+1) := by rw [Clock.tap];omega
  rw [delay,identified f l,f.2.1,e,same f l _ (Int.le_refl _)]
  rfl

theorem timing (l : radius c i<a.n) (w : Word) (v : Hands) :
    a.time w i v=Reader.due c w i v := by
  rw [time,alignment f l,f.1];rfl

theorem measured (l : radius c i<a.n) (w : Word) (v : Hands) :
    a.head w i v=Reader.look c w i v := by
  rw [head,timing f l,identified f l]
  exact light_cone (fun _ _ _ => same f l _ (by omega))

theorem follows (l : radius c i<a.n) (p : CTS.Program) (w : Word) :
    a.hands p w i=Reader.schedule c p w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have m : radius c i<a.n := by
      have u := c.decreasing (show 3*i+1<3*(i+1)+1 by omega)
      rw [position f,position f] at u
      omega
    rw [hands,Reader.schedule,ih m,measured f m]

theorem exact (p : CTS.Program) (w : Word) (i : Nat) :
    a.report p w i=if radius c i<a.n then some (Reader.tick c p w i,Reader.pin c p w i)
      else none := by
  rw [report,index f]
  by_cases l : radius c i<a.n
  · rw [if_pos (by omega),if_pos l,timing f l,follows f l,identified f l];rfl
  rw [if_neg (by omega),if_neg l]

theorem queue {p : CTS.Program} {w : Word} (h : Reader.Live p w) (l : radius c i<a.n) :
    (a.report p w i).map (fun q=>Reader.Leak.queue a.P a.d i q.1 q.2)=
      some (Fifo.line p w i) := by
  rw [exact f,if_pos l,f.1,f.2.1]
  exact congrArg some (Reader.Leak.recover c h i)

end Feed

theorem fits {c : Clock} {e : Row} {s : Nat → Bool} {n : Nat}
    (d : c.d≤164) (a : ∀j>164,c.x j=e j) (o : ∀i<n,s i=trace c.x 164 i) :
    (feed c.P c.d e s n).Fits c :=
  ⟨rfl,rfl,d,recovery a o⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
