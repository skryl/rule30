import Rule30.CompassBellCrestTempoFieldCarryPingFixed

/-! A trace table needs only the incoming selector and the current operand.
At offset 9228, the table itself supplies the next selector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Lilt (pulse)

variable {m : Menu} {x : Row} {r : Nat → Row} {a : Bool} {t i j k n : Nat}

variable {v : Menu} {y : Row}

theorem same (h : Choral.Loaded m i x) (g : Choral.Loaded v j y)
    (s : x 0=y 0) (o : m i=v j) (l : t<period) :
    atSite (run x) t=atSite (run y) t := by
  unfold atSite
  by_cases a : 7830≤t ∧ t<8604
  · rw [show t=7514+(t-7514) by omega,
      Echo.primer h (by omega),Echo.primer g (by omega),o]
  by_cases b : 9184≤t
  · apply Classical.byContradiction
    intro d
    exact ((Echo.late h g b l).mp d).2 (by rw [s,o])
  exact Echo.stable h g (by omega) (by unfold Echo.hazard Recur.gap;omega)

def sampleTurn (a b : Bool) (i : Nat) :=
  atSite (run (Choral.initial (fun _ => b) a)) i
def feedback (m : Menu) (s : Bool) : Nat → Bool
  | 0 => s
  | n+1 => !sampleTurn (feedback m s n) (m n) 9228

theorem reference (h : Choral.Loaded m i x) (l : t<period) :
    atSite (run x) t=sampleTurn (x 0) (m i) t :=
  same h (Choral.activated (fun _ => m i) (x 0)).1
    (Choral.activated _ _).2.symm rfl l

theorem next (a b : Bool) : (!sampleTurn a b 9228)=Recur.result a b := by
  obtain ⟨h,q⟩ := Choral.activated (fun _ => b) a
  have g := reply h 0
  rw [q,emits,Recur.state,Recur.state] at g
  rw [sampleTurn,show 9228=pulse 0 by rfl,g,Bool.not_not]

theorem selector (m : Menu) (s : Bool) (k : Nat) :
    feedback m s k=Recur.state m s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [feedback,next,ih,Recur.state]

theorem replay (h : Choral.Loaded m 0 x) (k : Nat) (l : i<period) :
    atSite (run x) (period*k+i)=sampleTurn (feedback m (x 0) k) (m k) i := by
  rw [selector,←(h.live k).2,atSite,run_add]
  exact reference (h.live k).1 l

theorem fixedReplay (w : Word) (d k i : Nat) (l : i<period)
    (p : period*k+i≤Peal.reaches w d) :
    atSite (Echo.orbit w d) (period*k+i)=
      sampleTurn (feedback (Echo.channel w) false k) (Echo.channel w k) i := by
  obtain ⟨h,g⟩ := Choral.loaded (Peal.deck w)
  have r := replay h k l
  rw [g] at r
  exact (Choral.oak w d _ p).trans r

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Ping
