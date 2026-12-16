import Rule30.QueueVetoDualSimulation

/-! An actual generated head, its later use on the same moving ray,
and a one-cell diagnostic affecting both the physical sensor and
the next parse. The width still selects one opportunity. -/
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

variable (w : Word) (b : Bool)

theorem summary (a : bit w b=false) :
    let n := w.length
    let c := clock w b
    let j := command n
    let t := instant w b j
    let e := instant w b (j+1)
    let v := visit w b
    let d := c.tap (j+1)
    t<v ∧ v<e ∧
    parse c 3 (c.row t) j [false]=true ∧
    (∀ k, Move c [2,1] (c.row t) k ↔ k=e-t) ∧
    (∀ u, t≤u → u≤v → c.row u d=false) ∧
    headSpot w b=point n v d ∧
    parse c 3 (c.row e) (j+1) []=true ∧
    Watched.Control.First (boot w b) (report n) ∧
    (∀ m r, ¬parse c m (view n (altered w b) e) (j+1) r=true) ∧
    (∀ k, ¬Watched.alarm.fires (altered w b k)) := by
  dsimp only
  rw [(Uniform.Decoy.trueSlot w b).mpr a,Uniform.Decoy.trueEmpty w b a,←rank,tap]
  obtain ⟨q,g,f⟩ := empties w b a
  have z := window w b
  refine ⟨z.1,z.2,q,g,?_,rfl,f,rings w b a,lostEmpty w b,vetoHead w b⟩
  intro u l h
  rw [row]
  exact held w b a u l h

theorem control (a : bit w b=true) :
    let n := w.length
    let c := clock w b
    let t := instant w b (command n)
    let v := visit w b
    let d := c.tap (rank n)
    v<t ∧ c.row v d=true ∧ c.row t d=true ∧
    (∀ m k r, ¬parse c m (view n (altered w b) t) k (true::r)=true) ∧
    (∀ k, ¬Watched.alarm.fires (clean w b k)) ∧
    (∀ k, ¬Watched.alarm.fires (altered w b k)) := by
  have q := (Uniform.generatedAt w b).1
  rw [a,if_pos rfl] at q
  have h := (Uniform.Decoy.timing w.length).2.1
  have r := (window w b).2
  refine ⟨by omega,?_,(genuine ..).trans a,lostOne w b a,quiet w b a,vetoHead w b⟩
  rw [tap,row]
  exact (sample w b).trans a

end Rule30.QueueVeto.Frontier.Dual
