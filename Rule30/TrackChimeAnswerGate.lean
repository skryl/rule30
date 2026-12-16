import Rule30.TrackChimePulse137Wait
import Rule30.QuickLibrarySteerDuetTie

namespace Rule30.TrackChime.Answer
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! Two literal pins in each block. Their change indicators
are a and b. Site j+168 is the physical AND after seven ticks. -/

abbrev Pair := Bool × Bool
abbrev Stream := List Pair
def cell (p : Pair) (i : Nat) :=
  if i=166 then p.1 else if i=170 then !p.2 else Steer.base (28+↑i)
def active (p : Pair) := p.1 || p.2
def andBit (p : Pair) := p.1 && p.2
def source : Pair → Nat
  | (false,false) => 0xfa703085cc2ce63b339da4ee725f91cfe07d381842e616731d99ced277392fc8e7f03e
  | (false,true)  => 0xfa703085cc2ce63b339da4ee725b91cfe07d381842e616731d99ced277392fc8e7f03e
  | (true,false)  => 0xfa703085cc2ce63b339da4ee725fd1cfe07d381842e616731d99ced277392fc8e7f03e
  | (true,true)   => 0xfa703085cc2ce63b339da4ee725bd1cfe07d381842e616731d99ced277392fc8e7f03e

def event (x : Row) (j : Int) (z : Bool) := Crank.set (run x 7) (j+168) z
def code (p : Pair) (z : Bool) :=
  Packet.evolve (source p) 7 ^^^ (if z=andBit p then 0 else 2^161)

structure Input (x : Row) (j : Int) (p : Pair) : Prop where
  far : 28≤j
  phase : j%137=28
  below : ∀i<j,x i=Steer.base i
  band : ∀i : Nat,i<280 → x (j+↑i)=cell p i

theorem unchanged (p : Pair) (i : Nat) (l : i<166) :
    cell p i=Steer.base (28+↑i) := by rw [cell,if_neg (by omega),if_neg (by omega)]

variable {x : Row} {j : Int} {p : Pair}

theorem Input.before (h : Input x j p) (i : Int) (l : i<j+166) :
    x i=Steer.base i := by
  by_cases a : i<j
  · exact h.below _ a
  let n := (i-j).toNat
  have e : i=j+↑n ∧ n<166 := by unfold n;omega
  have := h.phase
  rw [e.1,h.band n (by omega),unchanged _ _ e.2]
  unfold Steer.base;congr 2;omega

theorem Input.ready (h : Input x j p) : Packet.Has x j 280 (source p) := by
  intro i l
  rw [h.band i l]
  exact (by decide +kernel : ∀a b : Bool,∀k : Fin 280,
    (source (a,b)).testBit k.val=cell (a,b) k.val) p.1 p.2 ⟨i,l⟩

theorem Input.and (h : Input x j p) : run x 7 (j+168)=andBit p := by
  have y := h.ready.after (m:=266) 7 (by decide) 161 (by decide)
  rw [show j+↑(7:Nat)+↑(161:Nat)=j+168 by omega] at y
  exact y.symm.trans ((by decide +kernel : ∀a b : Bool,
    (Packet.evolve (source (a,b)) 7).testBit 161=andBit (a,b)) p.1 p.2)

theorem Input.update (h : Input x j p) (z : Bool) :
    Packet.Has (event x j z) (j+7) 266 (code p z) := by
  intro i l
  have y := h.ready.after (m:=266) 7 (by decide) i l
  have c : ∀a b z : Bool,∀k : Fin 266,(code (a,b) z).testBit k.val=
      if k.val=161 then z else (Packet.evolve (source (a,b)) 7).testBit k.val := by
    decide +kernel
  rw [event,Crank.set,c p.1 p.2 z ⟨i,l⟩]
  dsimp only
  by_cases g : i=161
  · rw [if_pos g,if_pos (by omega)]
  rw [if_neg g,if_neg (by omega)]
  exact y

theorem Input.native (h : Input x j p) : event x j (andBit p)=run x 7 := by
  funext i
  rw [event,Crank.set]
  split
  · rename_i e;rw [e,h.and]
  rfl

end Rule30.TrackChime.Answer
