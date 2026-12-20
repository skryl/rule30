import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTapCause
import Rule30.TrackSpoolForecastPin

/-!
Select an ordinal of the compressed tape before the run. That
high-phase Z cell drives the physical loop, while the original
external decoder reads through the next write epoch. The first
accepted letter of a marked frame is the current live flag. In an
unmarked live frame a single ordinal recognizes any requested
next controller letter.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
open DoubleRelay.Bobbin
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
set_option Elab.async false

def position (w : Word) (j : Nat) :=
  2^(Herald.depth w+2)*j+2^(Herald.depth w+1)
def signal (w : Word) (j : Nat) := bit w (position w j)
def seed (P w : Word) (f : Reel.Mask) (j n : Nat) :=
  board P (Pass.depth w) (Reel.echo P (Pass.depth w) f) (position w j) n w
def sample (P w : Word) (f : Reel.Mask) (j n i : Nat) :=
  observe P (seed P w f j n) (Pass.depth w) (position w j) w.length i
def Run (P w : Word) (f : Reel.Mask) (j n : Nat) (b : Bool) :=
  (∀i,i≤Reel.limit w → sample P w f j n i=
    iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)) ∧
    Branch (seed P w f j n) P (Pass.depth w) (P.length+1) n 0 b

theorem accepted (w : Word) (j : Nat) :
    2^(Pass.depth w)∣position w j ∧ Burst.odd (position w j) (Pass.depth w)=true := by
  have a : position w j=2^(Pass.depth w)*(2*j+1) := by
    change 2^(Herald.depth w+1+1)*j+2^(Herald.depth w+1)=2^(Herald.depth w+1)*(2*j+1)
    rw [Nat.pow_succ 2 (Herald.depth w+1),Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [a]
  refine ⟨Nat.dvd_mul_right _ _,?_⟩
  rw [Burst.odd,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),decide_eq_true (by omega)]

theorem selected (w : Word) (j : Nat) : (Herald.strip w)[j]?=w[position w j]? :=
  Herald.retained w j

theorem on (w : Word) (j : Nat) : signal w j=true ↔ (Herald.strip w)[j]?=some true := by
  rw [signal,bit,selected]
  cases w[position w j]? with
  | none => decide
  | some b => cases b <;> decide

variable {w P : Word} {k : Nat}

theorem same (P w : Word) (f : Reel.Mask) (j n : Nat) (i : Nat) (h : i≤Reel.limit w) :
    sample P w f j n i=Reel.observe P (Reel.seed P w f) (Pass.depth w) w.length i :=
  (installed P (Pass.depth w) (Reel.echo P (Pass.depth w) f) (position w j) n w).same h

theorem result (h : w.length%2^(k+2)=2^k) (g : P[0]?=some true)
    (f : Reel.Mask) (j n : Nat) : Run P w f j n (signal w j) := by
  obtain ⟨l,o⟩ := accepted w j
  refine ⟨fun i u => (same P w f j n i u).trans (Reel.through P f h u),?_⟩
  exact connection (D:=Reel.echo P (Pass.depth w) f) (w:=w) (n:=n) (position w j) l o g

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {v : List α}

include ne in
theorem current (g : Track.Ready c v) (u : Herald.Frames a c v w)
    (f : Reel.Mask) (n : Nat) :
    let b := signal w 0
    w[position w 0]?=some b ∧ (b=false ↔ Track.kind c v=.halt) ∧
    Run (a.program c) w f 0 n b := by
  obtain ⟨h,_,_,l⟩ := Herald.launch a c ne g u
  rw [selected] at h
  have e : signal w 0=Track.live (Track.entry c v) := by rw [signal,bit,h];rfl
  exact ⟨by rw [e];exact h,by
    rw [e,←Bool.not_eq_true,Track.entry_live]
    exact Decidable.not_not, result l (Herald.starts a c) f 0 n⟩

include ne in
theorem next (g : Track.Ready c v) (u : Forecast.Front a c v w)
    (f : Reel.Mask) (x : α) (n : Nat) :
    let j := Forecast.address a x
    let b := signal w j
    (Track.kind c v≠.halt → w[position w j]?=some b) ∧
    (b=true ↔ (Track.step c v)[0]?=some x) ∧
    Run (a.program c) w f j n b := by
  obtain ⟨l,d⟩ := Forecast.projection a c ne g u
  refine ⟨?_,(on w _).trans (Forecast.nextLetter a c ne g u x),result l (Herald.starts a c) f _ n⟩
  intro h
  rw [if_neg h] at d
  obtain ⟨y,_,t,_,_,e⟩ := d
  have z : Forecast.address a x<(Herald.strip w).length := by
    have r : Forecast.address a x<a.B/2 := a.inside _
    rw [e,Track.Alphabet.tape_cons,List.length_append,Track.Alphabet.block_length,Track.width]
    omega
  rw [signal,bit,←selected,List.getElem?_eq_getElem z]
  rfl

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
