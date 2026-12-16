import Rule30.QueueDialSweepGate

/-! A uniform installation with no input-dependent trajectory or rank search. All drives below the labels are fixed by the width. -/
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

open Frontier (cut flight edge)
open Frontier.Uniform (launch arrival)
open Duet (Entry)
def mouth (n : Nat) := cut n-3
def gate (n : Nat) : Row := fun i => decide (i=mouth n+1 ∨ i=mouth n+2)
def plate (n : Nat) := Copper.plug (gate n) (mouth n) 2
def corridor (n : Nat) := Frontier.Uniform.back Frontier.Uniform.blank (plate n) (cut n) (flight n) 0
def barrier (n : Nat) := Frontier.Uniform.back Frontier.high (corridor n) 0 1 3
def terminal (n : Nat) : Row := fun i => barrier n (i-↑(9*n+9:Nat))
def tailGate (n : Nat) := Duet.lay (Frontier.last n) false (terminal n)
def contact (n : Nat) := arrival n+2
def links (n : Nat) := contact n+1
def report (n : Nat) := contact n+(72+129*links n)
def hub (n : Nat) : Int := 41*↑(links n)
def station (n : Nat) := Copper.port (mouth n) (contact n)
def shift (n : Nat) := station n-hub n
def point (n t : Nat) (r : Int) := r+↑t-shift n
def top (n : Nat) := Frontier.crown n-shift n
def span (n : Nat) := (top n+328).toNat

variable (w : Word) (b : Bool)
def boards := Duet.prepare (Frontier.edge w.length) w (tailGate w.length)
def chain : Row := fun i =>
  if i<Frontier.edge w.length then boards w i else
  if i=Frontier.edge w.length then !b else decide (i=Frontier.crown w.length)
def line := Frontier.Uniform.back (chain w b) (chain w b) (Frontier.crown w.length) (Frontier.Uniform.launch w.length) 1
def start := Copper.place (line w b) (shift w.length)
def movie (t : Nat) := run (start w b) t

def encode : Encoding where
  left := Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start _ := -327
  data u := List.ofFn fun i : Fin (span u.tail.length) =>
    start u.tail (u.headD false) (-327+↑i.val)

theorem fitted (n : Nat) : aperture (plate n) (mouth n) := by
  have g := Copper.upper (gate n) (Coupler.install (mouth n-31) true) (mouth n) 2
  change aperture (Copper.stitch _ _ _ _) _
  rw [aperture,g _ (by omega),g _ (by omega),g _ (by omega)]
  simp [gate];omega

theorem low (n : Nat) (i : Int) (l : cut n≤i) : corridor n i=false :=
  Frontier.Uniform.east _ _ _ _ _ i l

theorem due (n : Nat) (i : Int) (l : i<cut n) :
    frame (corridor n) (flight n) i=plate n i := by
  apply Frontier.Uniform.reverse _ _ _ l
  intro t a k _
  clear a
  have e : frame Frontier.Uniform.blank t=Frontier.Uniform.blank := by
    induction t with
    | zero => exact Ruler.origin _
    | succ t ih => funext i;rw [HiddenTile.advance,ih];rfl
  rw [e,Nat.zero_testBit]
  rfl

theorem fromWest (n : Nat) (i : Int) (l : i<0) :
    frame (barrier n) 1 i=corridor n i := by
  apply Frontier.Uniform.reverse _ _ _ l
  intro t a k u
  rw [show t=0 by omega,Ruler.origin]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> rfl

theorem guard (n : Nat) : barrier n (-1)=true := by
  have a := fromWest n (-1) (by omega)
  have e : cut n≤ -1 := by
    have p : 0<Frontier.half n := Nat.two_pow_pos _
    unfold cut flight;omega
  have h : barrier n (-1+1)=true := Frontier.Uniform.east _ _ _ _ _ _ (by omega)
  rw [low n _ e,HiddenTile.advance,Ruler.origin,h,localRule] at a
  simpa using a

theorem entry : Entry (chain w b) (Frontier.edge w.length) (boards w) (!b) := by
  refine ⟨fun i h => by rw [chain,if_pos (by omega)],?_,by simp [chain]⟩
  rw [chain,if_pos (by omega)]
  exact Duet.prepare.reserve _ _ _ (Duet.low _ _ _)

theorem last :
    Entry (run (chain w b) (9*w.length)) (Frontier.last w.length) (tailGate w.length)
      (Duet.fold w (!b)) :=
  Duet.Entry.through (entry w b) (Duet.low _ _ _)

theorem above (i : Int) (h : Frontier.crown w.length≤i) : chain w b i=Frontier.train w b i := by
  simp only [chain,Frontier.train,if_neg (show ¬i<Frontier.edge w.length by unfold Frontier.crown at h;omega)]

theorem staged : frame (line w b) (Frontier.Uniform.launch w.length)=chain w b := by
  have h (t : Nat) (i : Int) (l : Frontier.crown w.length≤i) :
      frame (chain w b) t i=Frontier.train w b i := by
    rw [Ruler.same (above w b) _ _ l,Frontier.moving _ _ _ _ l]
  funext i
  by_cases g : i<Frontier.crown w.length
  · apply Frontier.Uniform.reverse _ _ _ g
    intro t _ k l
    rw [h _ _ (by omega)]
    exact Frontier.header _ _ k
  rw [line,Ruler.same (Frontier.Uniform.east _ _ _ _ _) _ _ (by omega),h _ _ (by omega),
    above _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sweep
