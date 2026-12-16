import Rule30.CompassQueueFlareFork
import Rule30.CompassQueueBinaryPath
import Rule30.CompassQueueFastFilm

/-! A one-entry Binary Queue. Every generated high appends 10.
Every generated low shortens the tape. The two generated commands
alternate indefinitely on the input 1. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
open Pulse (Word)
open Fast (Top Clock)
open Binary (age parse Move)
open Focus.Path (state)
open Ruler (frame)
set_option Elab.async false

def program : CTS.Program := ⟨1,by decide,fun _ => [true,false]⟩
def source := state program [true]
def time := Binary.elapsed program [true]

theorem dates : time 0=0 ∧ time 1=17 ∧ time 2=83 ∧ time 3=95 := by decide +kernel

theorem ordinary (k : Nat) :
    (source (2*k+1)).tape=[true,false] ∧ (source (2*k+2)).tape=[false,true,false] := by
  have turn (m : Nat) : source (m+3)=source (m+1) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show m+1+3=m+3+1 by omega]
      have step (d : Nat) : source (d+1)=CTS.next (source d) := Focus.Path.successor ..
      rw [step,step (m+1)]
      rw [ih]
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+3 by omega,show 2*(k+1)+2=2*k+1+3 by omega,turn,turn]
    exact ih

theorem ongoing (k : Nat) : Focus.Path.live program [true] k := by
  intro j _
  rcases (show j=0 ∨ j=2*((j-1)/2)+1 ∨ j=2*((j-1)/2)+2 by omega) with v|v|v
  · rw [v];exact List.cons_ne_nil _ _
  · change (source j).tape≠[]
    rw [v,(ordinary _).1]
    exact List.cons_ne_nil _ _
  change (source j).tape≠[]
  rw [v,(ordinary _).2]
  exact List.cons_ne_nil _ _

def seed : Nat := 0x23f73dc5ba1

structure Mount (c : Clock) (a : Int) : Prop where
  upper : Top c.x a seed
  period : c.P=8
  initial : c.E=9
  header : c.d=a+41

namespace Mount

variable {c : Clock} {a : Int} (h : Mount c a)
include h

theorem loaded : Binary.Loaded c program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      seed.testBit (41+i.val))=Fast.raw program := by decide +kernel
  refine Eq.trans ?_ g
  unfold Binary.table
  congr 1
  funext i
  rw [h.header,show a+41+↑i.val=a+↑(41+i.val:Nat) by omega,h.upper]

theorem runAt (t : Nat) (i : Int) : c.row t i=run c.x (8*t) (i+↑(8*t:Nat)) := by
  rw [Clock.row,h.period];rfl

theorem moves (k : Nat) :
    Binary.State c (source k) (time k) ∧
    parse c 2 (c.row (time k)) k (source k).tape=true ∧
    time k<time (k+1) ∧
    (∀ d,Move c [2] (c.row (time k)) d ↔ time k+d=time (k+1)) := by
  obtain ⟨v,p,d,b,m,l,_⟩ := Binary.move (w:=[true]) h.loaded h.initial (ongoing (k+1))
  change time k+d=time (k+1) at l
  refine ⟨v,p,by omega,?_⟩
  intro u
  rw [←l,Nat.add_left_cancel_iff]
  exact m u

theorem commands :
    (∀ t,Move c [2] (c.row 0) t ↔ t=17) ∧
    (∀ t,Move c [2] (c.row 17) t ↔ t=66) ∧
    (∀ t,Move c [2] (c.row 83) t ↔ t=12) ∧
    (∀ t,Move c [2] (c.row 95) t ↔ t=264) := by
  have e : time 4=359 := by decide +kernel
  obtain ⟨a,b,d,g⟩ := dates
  have m (k : Nat) := (h.moves k).2.2.2
  refine ⟨?_,?_,?_,?_⟩ <;> intro t
  · have q := m 0 t
    rw [a,b,Nat.zero_add] at q
    exact q
  · have q := m 1 t
    rw [b,d] at q
    exact q.trans (by omega)
  · have q := m 2 t
    rw [d,g] at q
    exact q.trans (by omega)
  have q := m 3 t
  rw [g,e] at q
  exact q.trans (by omega)

end Mount

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
