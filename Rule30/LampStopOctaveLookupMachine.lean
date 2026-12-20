import Rule30.LampStopOctaveLookupStation
import Rule30.LampStopOctaveAlarm

/-!
Finite launch and causal continuation. Each station has a preassigned
absolute site independent of selected addresses. Its first valid mark
contains the actual bit controlling the sign of the next count. Replacing
just that bit at that time gives the entire remaining program its new sign.
-/
namespace Rule30.LampStop.Octave.Lookup
open Grid.Revisit.PhaseCounter.Delay
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Wander (Cmd space time value Live)

def elapsed (v : List Op) := 3552*v.length
def start (v : List Op) (u : List Stage) := port (elapsed v) u+1224*↑v.length
def load (i : Fin 8) (v : List Op) (u : List Stage) : Row :=
  let w := Shield.shield (port (elapsed v) u) (elapsed v) (program u)
  launch (tape (start v u) v w) (start v u) i

theorem supply (i : Fin 8) (v : List Op) (u : List Stage) :
    Edge (run (load i v u) (elapsed v)) (port (elapsed v) u) .a (execute v i) ∧
    ∀r,r<port (elapsed v) u → run (load i v u) (elapsed v) r=
      Shield.shield (port (elapsed v) u) (elapsed v) (program u) r := by
  let w := Shield.shield (port (elapsed v) u) (elapsed v) (program u)
  obtain ⟨a,b⟩ := starts (tape (start v u) v w) (start v u) i
  have e := flow a b
  rw [show start v u-1224*↑v.length=port (elapsed v) u by unfold start;omega] at e
  exact e

theorem bounded (i : Fin 8) (v : List Op) (u : List Stage) :
    (∀r,r<Shield.cutoff (port (elapsed v) u) (elapsed v) (program u) →
      load i v u (r-40596)=load i v u r) ∧
    (∀r,start v u+305≤r → load i v u r=false) :=
  ⟨Shield.periodic (supply i v u).2,silent _ _ _⟩

variable {x : Row} {u v : List Stage} {d : Bool}

theorem Active.raw (h : Active x u d) : x (stations u)=d := by
  obtain ⟨_,a⟩ := h
  have g := a.1.raw
  rwa [Int.sub_add_cancel] at g

theorem Active.set (h : Active x u d) (b : Bool) :
    Active (put x (stations u) b) u b := by
  obtain ⟨w,a⟩ := h
  have g := a.write b
  rw [Int.sub_add_cancel] at g
  exact ⟨w,g⟩

theorem Active.next (h : Active x (v++u) d) :
    Active (run x (time d (trail v u d))) u (compute v d) := by
  obtain ⟨w,a⟩ := h
  obtain ⟨z,e⟩ := split_program v u d
  rw [e,List.append_assoc,List.append_assoc] at a
  have g := (a.go (u:=trail v u d)).physical
  have f := travel v u d
  have l := f.distance
  rw [f.result,show stations (v++u)-519-↑(space (trail v u d))+↑(time d (trail v u d))=
    stations u-519 by omega] at g
  exact ⟨z++w,g⟩

theorem Active.final (h : Active x u d) :
    run x (time d (trail u [] d)) 0=compute u d :=
  (Active.next (u:=[]) (v:=u) (by simpa using h)).raw

theorem station (i : Fin 8) (ops : List Op) (v u : List Stage) (q : execute ops i=pin d) :
    let x := load i ops (v++u)
    let r := date (elapsed ops) v u d
    Path.Report x (stations u) r (compute v d) ∧ Active (run x r) u (compute v d) := by
  obtain ⟨a,b⟩ := supply i ops (v++u)
  rw [q] at a
  exact report v u a b

def dispatch (ops : List Op) (f : Fin 8 → Bool) :=
  ops++compile (fun i => pin (f i))

theorem result (i : Fin 8) (ops : List Op) (f : Fin 8 → Bool) (u : List Stage) :
    let d := f (execute ops i)
    let v := dispatch ops f
    Path.Report (load i v u) 0 (date (elapsed v) u [] d) (compute u d) := by
  let d := f (execute ops i)
  have q : execute (dispatch ops f) i=pin d := by rw [dispatch,execute_append,correct]
  have r := (station i (dispatch ops f) u [] q).1
  rwa [List.append_nil] at r

theorem causal (i : Fin 8) (ops : List Op) (f : Fin 8 → Bool) (v u : List Stage) :
    let d := f (execute ops i)
    let s := dispatch ops f
    let x := load i s (v++u)
    let r := date (elapsed s) v u d
    Path.Report x (stations u) r (compute v d) ∧
    (∀b,run (put (run x r) (stations u) b) (time b (trail u [] b)) 0=compute u b) := by
  let d := f (execute ops i)
  have q : execute (dispatch ops f) i=pin d := by rw [dispatch,execute_append,correct]
  obtain ⟨a,b⟩ := station i (dispatch ops f) v u q
  exact ⟨a,fun e => (b.set e).final⟩

end Rule30.LampStop.Octave.Lookup
