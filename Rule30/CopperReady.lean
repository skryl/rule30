import Rule30.CopperStart
import Rule30.CopperCarrier

/-! The same physical elapsed time from each genuine head launch,
independent of the tape suffix. Preparing the lower carrier still
uses the installation age and the prescribed contact date. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

theorem head (q : Queue.Panel) (j : Nat) (b : Bool) (u : Word) :
    frame (q.deck j (b::u)) (q.P*2^j) (q.tap (j+1))=(!b) := by
  have v : watch j []=2^j := by rw [scale,show 2^(3+3*([] : Word).length)-
    (7+8*Queue.body [])=1 by decide,Nat.mul_one]
  rw [←v]
  cases b with
  | false => exact (low q j [] u).2
  | true => exact (reach _ _ (j+1) _ (high q j [] u) (by simp [Queue.limit])).2.2.1

variable (p : Program) (j : Nat)

def date := (Queue.panel p).P*2^j
def station := port ((Queue.panel p).tap (j+1)) (date p j)
def prepared (t : Nat) := carrier p (j+1) (t+date p j)

theorem ready (t : Nat) :
    Coupler.Panel (run (frame (prepared p j t).u t) (date p j)) (station p j) := by
  let d := date p j
  let s := prepared p j t
  let r := (Queue.panel p).tap (j+1)
  have c : Coupler.Panel (run s.u (t+d)) (port r (t+d)) :=
    (fit _ _ _).1
  refine ⟨?_,?_⟩
  · intro i
    rw [←physical,show station p j-↑i+↑t=port r (t+d)-↑i by
      unfold station port d r;omega]
    exact c.1 i
  intro i a
  rw [←physical,show station p j+1+↑i+↑t=port r (t+d)+1+↑i by
    unfold station port d r;omega]
  exact c.2 i a

variable (b : Bool) (u : Word)

def device := prepared p j ((Queue.panel p).P*Queue.launch j (b::u))
def installed := (device p j b u).deck j (b::u)

theorem mounted : Coupler.Panel (run (installed p j b u) (date p j)) (station p j) :=
  ready p j ((Queue.panel p).P*Queue.launch j (b::u))

theorem kept (i : Int) (h : (Queue.panel p).tap (j+1)≤i) :
    installed p j b u i=(Queue.panel p).deck j (b::u) i := by
  let s := device p j b u
  have e := s.preserved (Queue.launch j (b::u)) i h
  rw [show s.E=0 from rfl,Nat.zero_add] at e
  exact e

theorem trigger :
    run (installed p j b u) (date p j) (station p j+31)=(!b) := by
  rw [station,port,show (Queue.panel p).tap (j+1)-31+↑(date p j)+31=
      (Queue.panel p).tap (j+1)+↑(date p j) by omega]
  exact (Ruler.same (kept p j b u) (date p j) _ (Int.le_refl _)).trans
    (head _ _ _ _)

end Rule30.Copper
