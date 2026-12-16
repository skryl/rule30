import Rule30.QueueDialStrikeGate

/-! The read, output and downstream geometry depend only on length. The train is staged early enough to reach the real rank one tick after the read. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
set_option maxRecDepth 4096

def pick (n : Nat) := 7*Frontier.power n-Frontier.Uniform.epoch n
def contact (n : Nat) := pick n+6
def links (n : Nat) := contact n+1
def report (n : Nat) := contact n+(72+129*links n)
def hub (n : Nat) : Int := 41*↑(links n)
def tapAt (n : Nat) : Int := hub n+33

variable (w : Word) (b : Bool)
def lag := Frontier.reach (Frontier.pin w b)-1
def beginAt := pick w.length-(Frontier.ready w.length+lag w b)
def low := Frontier.pin w b-8
def station := Copper.port (low w b) (contact w.length)
def shift := station w b-hub w.length
def point (t : Nat) (i : Int) := i+↑t-shift w b

theorem epochBound (n : Nat) : Frontier.Uniform.epoch n≤Frontier.power n := by
  have h := Frontier.geometry n
  exact Nat.pow_le_pow_right (by decide) (show Frontier.length n+1≤Frontier.command n by omega)

theorem priced (n : Nat) : Frontier.Uniform.epoch n+pick n=7*Frontier.power n := by
  have := epochBound n;unfold pick;omega

theorem readyAt :
    beginAt w b+(Frontier.ready w.length+lag w b)=pick w.length ∧ Frontier.Uniform.slot w b<beginAt w b := by
  have g := (Frontier.bounded w b).2
  rw [Frontier.twice] at g
  have := Frontier.smallReady w.length
  have := epochBound w.length
  have := Frontier.Uniform.costs w b
  have := priced w.length
  unfold beginAt lag Frontier.Uniform.slot
  omega

theorem geometry :
    point w b (pick w.length) (Frontier.pin w b)=tapAt w.length ∧
    point w b (contact w.length) (low w b)=hub w.length+31 := by
  unfold point shift station Copper.port low contact tapAt
  omega

theorem date :
    Frontier.Uniform.instant w b (Frontier.command w.length)=pick w.length+
      (if Parity.bit w b then 3*Frontier.half w.length else 0) := by
  change Frontier.Uniform.slot w b+Frontier.activation w b=_
  rw [Frontier.alternatives]
  have := (Frontier.Uniform.aligned w b).1
  have := Frontier.startCost w b
  have := priced w.length
  omega

theorem order (h : Parity.bit w b=false) :
    Frontier.Uniform.instant w b (Frontier.command w.length+1)<report w.length := by
  have v := (Frontier.Uniform.priced w b (Frontier.command w.length+1) (Or.inr (by omega))).2.1
  change Frontier.Uniform.epoch w.length+_=age _ (Frontier.current w b _).tape at v
  rw [show (Frontier.current w b (Frontier.command w.length+1)).tape=[] from Frontier.drain w b h,
    age,Nat.pow_succ',←Frontier.power,show Binary.body []=0 from rfl] at v
  have := epochBound w.length
  have := priced w.length
  unfold report links contact
  omega

theorem before : frame (Frontier.pulse w b) (lag w b) (Frontier.pin w b)=false := by
  have a := (Frontier.advance (Frontier.initial w b) (lag w b)).1.1
  have p := Frontier.west w b
  exact a _ (by unfold lag Frontier.reach Frontier.lead;split <;> omega)

theorem value : frame (Frontier.pulse w b) (lag w b+1) (Frontier.pin w b)=Parity.bit w b := by
  have u := (Frontier.bounded w b).1
  rw [lag,Nat.sub_add_cancel u]
  exact Frontier.carried _ _ _ (Frontier.west ..)



end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
