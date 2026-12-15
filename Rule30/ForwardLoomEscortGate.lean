import Rule30.ForwardLoomEscortClock

/-! A symbol or timing witness on the actual Queue reference can now
control an arbitrarily long list of tests and state changes. -/
namespace Rule30.ForwardLoom.Escort
open Weave (Script score)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Scale (detector)
open Ruler (frame)

def adjust (s : Bool) (w : Script) := if s then w else none::w

theorem adjust_score (s b : Bool) (w : Script) :
    score (adjust s w) b=score w (b==s) := by
  cases s <;> cases b <;> simp [adjust,score,Weave.points,Weave.update]

structure Gate where
  work : Script
  limit : Nat
  ref : Clock
  address : Nat
  age : Nat

namespace Gate
variable (g : Gate) (e : Nat)

def sense := Focus.sense g.ref g.address
def program := adjust g.sense g.work
def ticks := g.ref.P*g.age
def pin := key g.program g.ticks
def row := panel g.program g.limit g.ticks (Focus.age g.ref e) (g.address+1)
def sample := g.ref.row (e+g.age) (g.ref.tap (g.address+1))
def answer := g.sample e==g.sense
def edited := Weave.edit (run (g.row e) g.ticks) (Scale.start (guard g.ticks g.program))

theorem touch : run (g.row e) g.ticks g.pin=g.sample e := by
  rw [row,pin,contact,sample,←Focus.aged,Focus.location]
  rfl

theorem heard : detector.eventually (g.row e) ↔ score g.work (g.answer e)<g.limit := by
  rw [row,test,program,adjust_score,answer,sample,←Focus.aged,Focus.location]
  rfl

theorem intervention :
    detector.eventually (g.edited e) ↔ score g.work (!(g.answer e))<g.limit := by
  rw [edited,row,panel,change]
  have h : run (feed g.program g.ticks (Focus.age g.ref e) (g.address+1))
      g.ticks (key g.program g.ticks)=g.sample e := by
    rw [native,show key g.program g.ticks+offset g.program g.ticks (Focus.age g.ref e)
      (g.address+1)=(Focus.age g.ref e).tap (g.address+1)+↑g.ticks by unfold offset origin;omega,
      sample,←Focus.aged,Focus.location]
    rfl
  rw [h,program,adjust_score,answer]
  cases g.sample e <;> cases g.sense <;> rfl

theorem quiet {u : Nat} (h : u≤g.ticks) : ¬detector.fires (run (g.row e) u) :=
  earlier _ _ _ _ h

theorem letter {v : List Bool} (a : e+g.age=launch g.address v) :
    g.answer e=true ↔ v.head?=some true := by
  have z := Key.head (c:=Focus.age g.ref e) (n:=g.age) (j:=g.address) (w:=v) a
  rw [Focus.polarity,Focus.location,Focus.aged] at z
  rw [answer,beq_iff_eq]
  exact z

variable {r : Nat} (p : g.ref.P=2^r)

def meter (p : g.ref.P=2^r) := clock g.program g.limit g.ticks (Focus.age g.ref e)
  (g.address+1) p

theorem location : (g.meter e p).tap (g.address+1)+↑g.ticks=g.pin := by
  rw [meter,selected,origin,Int.sub_add_cancel]
  rfl

theorem calibrated {a : CTS.Program} (h : g.ref.Loaded a) : (g.meter e p).Loaded a :=
  (table g.program g.limit g.ticks (Focus.age g.ref e) (g.address+1) p _).trans
    (Focus.agedLoaded _ _ h)

theorem real : run (g.row e) g.ticks g.pin=
    (g.meter e p).row g.age ((g.meter e p).tap (g.address+1)) := by
  rw [Clock.row,Ruler.frame,show (g.meter e p).P*g.age=g.ticks from rfl,g.location e p]
  rfl

theorem present :
    let c := g.meter e p
    let t := g.ticks
    let a := g.address
    let r := g.pin
    c.x=g.row e ∧ c.tap (a+1)+↑t=r ∧
    run c.x t r=c.row g.age (c.tap (a+1)) ∧
    (∀ u≤t, ¬detector.fires (run c.x u)) :=
  ⟨rfl,g.location e p,g.real e p,fun _ h => g.quiet e h⟩

end Gate
end Rule30.ForwardLoom.Escort
