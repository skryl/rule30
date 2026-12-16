import Rule30.QueueDialGlideSignal

/-! The public path supplies the delay for a single block and the phase of the periodic reference. No input offset enters a running test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit

local notation "lag" => Penta.Path.lag

def hop (t : Nat) := t+delay 0 (lag t)
def next (t : Nat) : Nat → Nat
  | 0 => t
  | k+1 => hop (next t k)

def same (x : Nat → Bool) (t h : Nat) := early x t h=late x t h
def bitAt (x : Nat → Bool) (t h : Nat) := early x t h==rail (-↑(lag t))
def test (x : Nat → Bool) (t h k : Nat) (b : Bool) :=
  (∀j<k,same x (next t j) h) ∧ ¬same x (next t k) h ∧ b=bitAt x (next t k) h

variable (p : CTS.Program) (w : Word) (n : Nat)
def skips := target p w n-entry p w n

theorem phase (d : Nat) (l : n<d) : lag (mark p w n d)=pad p w+d := by
  have g := inside p w n d l
  rw [block,←Nat.add_assoc] at g
  apply Penta.Path.focus _ (Nat.lt_of_le_of_lt (Nat.le_add_right ..) g)
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem carry (d : Nat) (l : n<d) : hop (mark p w n d)=mark p w n (d+1) := by
  have f := grows (pad p w) d
  rw [hop,phase _ _ _ _ l,delay,block,block,Nat.zero_add,Nat.zero_add,mark,mark]
  unfold block at *
  rw [←Nat.add_assoc (pad p w) d 1] at *
  omega

theorem along (k : Nat) : next (stamp p w n) k=mark p w n (entry p w n+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := deep p w n
    rw [next,ih,carry _ _ _ _ (by omega),Nat.add_assoc]

theorem prior (k : Nat) (l : k<skips p w n) :
    same (stream p w) (next (stamp p w n) k) (H p w n) := by
  have g := deep p w n
  unfold skips at l
  rw [along];exact clear p w n _ (by omega) (by omega)

theorem arrived : next (stamp p w n) (skips p w n)=mark p w n (target p w n) := by
  rw [along,skips,Nat.add_sub_of_le (ahead p w n)]

theorem polarity (d : Nat) (l : n<d) : rail (-↑(lag (mark p w n d)))=rail (-↑d) := by
  rw [phase p w n d l,rail,rail]
  apply Flare.same
  unfold pad
  omega

theorem identified (b : Bool) (v : Word) (y : flow p w n=b::v) :
    bitAt (stream p w) (next (stamp p w n) (skips p w n)) (H p w n)=b := by
  rw [bitAt,arrived,polarity p w n _ (Nat.lt_of_lt_of_le (deep ..) (ahead ..)),raw p w n b v y]

theorem found (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    test (stream p w) (stamp p w n) (H p w n) k c ↔ k=skips p w n ∧ c=b := by
  have z : ¬same (stream p w) (next (stamp p w n) (skips p w n)) (H p w n) := by
    rw [arrived];exact crossed p w n
  constructor
  · rintro ⟨h,l,a⟩
    rcases Nat.lt_trichotomy k (skips p w n) with s|s|s
    · exact False.elim (l (prior p w n _ s))
    · rw [s,identified p w n b v y] at a;exact ⟨s,a⟩
    exact False.elim (z (h _ s))
  rintro ⟨rfl,rfl⟩
  exact ⟨prior p w n,z,(identified p w n c v y).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
