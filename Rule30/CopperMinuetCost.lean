import Rule30.CopperAriaResult
import Rule30.DoubleRelayBobbinTrackLatchGaps
import Rule30.DoubleRelayBobbinTrackLatchCost

/-! The fixed Script interpreter has no unknown phase on its terminal cycle. All widths and all programs return on the same grid of forty literal commands. -/
namespace Rule30.Copper.Minuet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Latch (machine Emitter initial seed)

def fee (P : Word) (s : Weave.State) := Weave.cost (machine P).compile s

theorem price (P : Word) (s : Weave.State) :
    fee P s=20*s.2.length+8*P.length*(if s.1 then Forte.population s.2 else 0) := by
  rcases s with ⟨p,w⟩
  cases p
  · rw [fee,Track.Latch.Silence.price]
    simp
  change 8*w.length+(Forte.fragment P w).length=20*w.length+8*P.length*Forte.population w
  rw [Forte.emitted]
  omega

theorem twenty {P : Word} (e : P.length%5=0) (s : Weave.State) : fee P s%20=0 := by
  obtain ⟨i,a⟩ := Nat.dvd_of_mod_eq_zero e
  rw [price,a,←Nat.mul_assoc 8 5,Nat.mul_assoc (8*5)]
  omega

theorem counted {P : Word} (e : P.length%5=0) (s : Weave.State) (k : Nat) :
    Weave.clock (machine P).compile s k%20=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Weave.clock,Nat.add_mod,ih,←fee,twenty e]

private theorem modFive (n : Nat) (h : n+1=12885098496) : n%5=0 := by omega

def Regular (P : Word) := P.length%5=0

private theorem timed {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (h : (Track.Latch.enlarge a).size c=12885098496) : Regular (Track.Latch.strip a c) :=
  modFive _ ((Track.Latch.strip_length a c).trans h)

theorem valid : Regular (Track.Latch.strip alphabet controller) :=
  timed alphabet controller Track.Latch.Script.header_length

variable {P v : Word} {H : Prop}

def Return (P v : Word) (k : Nat) := iterateSource CTS.next (initial P v) (40*k)=seed P

theorem stable (g : Emitter P v H) (e : P.length%5=0) (h : H) :
    ∃N,∀k,N≤k → Return P v k := by
  obtain ⟨i,y⟩ := g.singleton.mpr h
  let t := Weave.clock (machine P).compile (false,v) i
  have a : iterateSource CTS.next (initial P v) t=seed P :=
    ((machine P).reached _ _).trans (congrArg (Weave.start (machine P).compile) y)
  have b : t%8=0 := by rw [←Track.Latch.Clock.phase g,a];rfl
  have c : t%20=0 := counted e _ _
  refine ⟨t/40,fun k d => ?_⟩
  rw [Return,show 40*k=t+40*(k-t/40) by omega,Code.plus,a,Track.Latch.cycle]

theorem sound (g : Emitter P v H) {k : Nat} (z : Return P v k) : H :=
  g.explicit.mp ⟨40*k,Track.Latch.sample _ z⟩

end Rule30.Copper.Minuet
