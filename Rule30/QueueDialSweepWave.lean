import Rule30.QueueDialSweepLoad

/-! A blank corridor carries the leading pair across every candidate site to the same receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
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
open HiddenTile
set_option maxRecDepth 4096

open Frontier (cut flight)
open Frontier.Uniform (arrival)
variable (w : Word) (b : Bool)

def input := frame (line w b) (arrival w.length)
def output := frame (line w b) (contact w.length)
def tip (u : Nat) : Int := -2*↑u

theorem geometry (n : Nat) : point n (contact n) (mouth n)=hub n+31 := by
  unfold point shift station Copper.port;omega

theorem feed {n : Nat} {x : Row} (h : ∀i<cut n,x i=plate n i) :
    Coupler.Panel (frame x 2) (mouth n-31) ∧ frame x 2 (mouth n)=leads x (cut n) := by
  have e : mouth n+3=cut n := by unfold mouth;omega
  obtain ⟨a,q⟩ := (fitted n).lower (y:=x) (by rw [e];exact h)
  refine ⟨(Coupler.panel (mouth n-31) true).free ?_,by rw [a.send,e]⟩
  intro i l
  rw [q _ (by omega),plate,Copper.plug,Copper.lower _ _ _ _ _ (by omega)]

theorem panel : Coupler.Panel (run (line w b) (contact w.length)) (station w.length) := by
  have m : Coupler.Panel (output w b) (mouth w.length-31) := by
    rw [output,contact,Ruler.add];exact (feed (lowerAt w b)).1
  constructor
  · intro i
    rw [station,Copper.port,show mouth w.length-31+↑(contact w.length)-↑i=
      mouth w.length-31-↑i+↑(contact w.length) by omega]
    exact m.1 i
  intro i h
  rw [station,Copper.port,show mouth w.length-31+↑(contact w.length)+1+↑i=
    mouth w.length-31+1+↑i+↑(contact w.length) by omega]
  exact m.2 i h

theorem wave (u : Nat) (i : Int) (l : cut w.length≤i) :
    frame (line w b) (Strike.pick w.length+u) i=frame (Frontier.pulse w b) u i := by
  rw [Ruler.add];exact Ruler.same (upperAt w b) _ _ l

theorem atTip : leads (input w b) (cut w.length)=Parity.bit w b := by
  have g := (Frontier.advance (Frontier.initial w b) (flight w.length)).1
  rw [leads,input,←(duration _).2,wave _ _ _ _ (by omega),wave _ _ _ _ (by omega)]
  cases e : Parity.bit w b <;> rw [e] at g
  · rw [g.1 _ (by unfold cut Frontier.lead;simp;omega),
      g.1 _ (by unfold cut Frontier.lead;simp;omega)];rfl
  have u : cut w.length=Frontier.lead true-2*↑(flight w.length) := by
    unfold cut Frontier.lead;simp;omega
  rw [u,g.2];rfl

theorem atSocket : output w b (mouth w.length)=Parity.bit w b := by
  rw [output,contact,Ruler.add,(feed (lowerAt w b)).2]
  exact atTip w b

theorem observe (t : Nat) (i : Int) :
    movie w b t (point w.length t i)=frame (line w b) t i := by
  rw [movie,start,Copper.translate,point,frame]
  congr 1
  omega


theorem measured : movie w b (contact w.length) (hub w.length+31)=Parity.bit w b := by
  rw [←geometry,observe];exact atSocket w b

theorem atHub : Coupler.Panel (movie w b (contact w.length)) (hub w.length) := by
  have a := panel w b
  constructor
  · intro i
    rw [movie,start,Copper.translate,
      show shift w.length+(hub w.length-↑i)=station w.length-↑i by unfold shift;omega]
    exact a.1 _
  intro i l
  rw [movie,start,Copper.translate,
    show shift w.length+(hub w.length+1+↑i)=station w.length+1+↑i by unfold shift;omega]
  exact a.2 _ l



end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
