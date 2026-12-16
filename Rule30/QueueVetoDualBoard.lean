import Rule30.QueueVetoDualPlate

/-! Mount the two-cell receiver under the physical uniform chain.
All moving coordinates at and above the cut stay unchanged. -/
namespace Rule30.QueueVeto.Frontier.Dual
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)

def date (n : Nat) := arrival n+2
def report (n : Nat) := date n+(72+129*links n)
def shift (n : Nat) := Uniform.shift n-1
def point (n t : Nat) (i : Int) := i+↑t-shift n
def view (n : Nat) (z : Nat → Row) (t : Nat) : Row := fun i => z t (point n t i)
def amount (x : Row) (n : Nat) := x (cut n) || x (cut n+1)

theorem align (n : Nat) : point n (date n) (cut n-3-31)=hub n := by
  unfold point date shift Uniform.shift Uniform.hubAt Copper.port hub
  omega

theorem enough (n : Nat) : date n<links n := by
  have h : 0<power n := Nat.two_pow_pos _
  unfold date links Uniform.arrival
  omega

theorem timer (n : Nat) : arrival n=signalAt n+flight n := by
  rw [←Uniform.duration,←Nat.add_assoc];rfl

theorem later {z : Nat → Row} {t : Nat} (h : ∀ u, z (t+u)=run (z t) u) (s v : Nat) (a : t≤s) :
    z (s+v)=run (z s) v := by
  rw [show s=t+(s-t) by omega,Nat.add_assoc,h,h,run_add]

theorem flow (n : Nat) {z : Nat → Row} {t : Nat}
    (h : ∀ u, z (t+u)=run (z t) u) (u : Nat) :
    view n z (t+u)=frame (view n z t) u := by
  funext i
  have q : view n z t=Copper.place (z t) (↑t-shift n) := by
    funext k
    rw [view,Copper.place,point]
    congr 1;omega
  rw [q,frame,Copper.translate,view,h,point]
  congr 1;omega

theorem mount {n : Nat} {z : Nat → Row}
    (f : ∀ u, z (arrival n+u)=run (z (arrival n)) u)
    (h : Loaded (view n z (arrival n)) (cut n)) :
    Coupler.Panel (z (date n)) (hub n) ∧
    z (date n) (origin n)=amount (view n z (arrival n)) n := by
  have a := h.panel
  have g := h.output
  rw [←flow n f,←date] at a g
  have e := align n
  constructor
  · constructor
    · intro i
      have u := a.1 i
      rw [view,show point n (date n) (cut n-3-31-↑i)=hub n-↑i by unfold point at *;omega] at u
      exact u
    intro i l
    have u := a.2 i l
    rw [view,show point n (date n) (cut n-3-31+1+↑i)=hub n+1+↑i by unfold point at *;omega] at u
    exact u
  rwa [view,show point n (date n) (cut n-3)=origin n by
    unfold point at *;unfold origin;unfold hub at e;omega] at g

variable (w : Word) (b : Bool)

def line := Copper.stitch (Uniform.line w b) (strip (cut w.length-3))
    (cut w.length) (arrival w.length)
def boot := Copper.place (line w b) (shift w.length)
def clean := run (boot w b)

theorem physical (t : Nat) : view w.length (clean w b) t=frame (line w b) t := by
  funext i
  rw [view,clean,boot,Copper.translate,point,frame]
  congr 1;omega

theorem staged (t : Nat) (i : Int) (l : cut w.length≤i) :
    view w.length (clean w b) t i=frame (Uniform.line w b) t i := by
  rw [physical,line,Ruler.same (Copper.upper _ _ _ _) _ _ l]

theorem exposed (t : Nat) (i : Int) (l : cut w.length≤i) :
    view w.length (clean w b) (signalAt w.length+t) i=frame (pulse w b) t i := by
  rw [staged _ _ _ _ l,Ruler.add]
  exact Ruler.same (Uniform.upperAt w b) t i l

theorem tray : Loaded (view w.length (clean w b) (arrival w.length)) (cut w.length) := by
  rw [physical]
  exact ⟨Copper.lower _ _ _ _⟩

end Rule30.QueueVeto.Frontier.Dual
