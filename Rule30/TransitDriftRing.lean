import Rule30.TransitDriftFlat

/-!
Always-on single-bit alarms along walks strictly inside both fronts
fail for the Ring pilot, regardless of the initial detector offset.
The four silent inputs used here consist of two terminating tapes
with no mark and two phases of the same unmarked six-step cycle.
-/
namespace Rule30.Transit.Drift.Hex
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next)
open Plan (pilot)
open Ring (code launch)
open Packet (Has evolve)

def reports (w : Word) := Halts next pilot.marked (initial pilot.prog w)
def off (x : Row) := ∃ w, ¬reports w ∧ x=code.row w

theorem single : ¬reports [false] := by
  rintro ⟨m,g⟩
  cases m with
  | zero => have := g.2;contradiction
  | succ m =>
    rw [iterateSource] at g
    exact Queue.silent (p:=pilot)
      (c:=next (initial pilot.prog [false])) rfl m g

private theorem circuit (w : Word)
    (p : iterateSource next (initial pilot.prog w) 6=initial pilot.prog w)
    (q : ∀ j : Fin 6, ¬pilot.marked (iterateSource next (initial pilot.prog w) j.val)) :
    ¬reports w := by
  rintro ⟨m,h⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases z : m<6
    · exact q ⟨m,z⟩ h
    have e : iterateSource next (initial pilot.prog w) m=
        iterateSource next (initial pilot.prog w) (m-6) := by
      calc
        _ = iterateSource next (initial pilot.prog w) (m-6+6) := by
          rw [Nat.sub_add_cancel (by omega)]
        _ = iterateSource next (iterateSource next (initial pilot.prog w) 6) (m-6) := rfl
        _ = _ := by rw [p]
    rw [e] at h
    exact ih (m-6) (by omega) h

theorem one : ¬reports [true] :=
  circuit _ rfl (by unfold Plan.Target.marked;decide +kernel)

theorem pair : ¬reports [false,true] :=
  circuit _ rfl (by unfold Plan.Target.marked;decide +kernel)

theorem split15 : Split off (-15) := by
  refine ⟨_,_,⟨_,single,rfl⟩,⟨[],Ring.miss,rfl⟩,?_⟩
  intro t
  have u := fixed 13 1 95 (by decide) t
  rw [taps.1] at u
  rw [Ring.encoded,Ring.encoded]
  exact u

theorem split16 : Split off (-16) := by
  refine ⟨_,_,⟨_,pair,rfl⟩,⟨_,single,rfl⟩,?_⟩
  intro t
  have u := fixed 203 2 767 (by decide) t
  rw [taps.2] at u
  rw [Ring.encoded,Ring.encoded]
  exact u

theorem edge : Center.Edge (code.row []) (-834) := by
  rw [Ring.encoded]
  exact Beam.edge 13

def segment (t : Nat) := evolve (raw 850) t

theorem segment_ok (w : Word) (bound : 850+2*(32*launch 0 w+1)≤16384) :
    Has (code.row w) (-850) 850 (segment (32*launch 0 w+1)) := by
  let t := 32*launch 0 w+1
  have h := flatHas 850 (by decide) _ bound
  intro i hi
  rw [segment,h.after (m:=850) t (Nat.le_refl _) i hi,Ring.encoded,Ring.row,
    HeadPilot.live,HeadPilot.lower _ _ (by omega),Ruler.frame,
    show -↑(850:Nat)+↑t+↑i= (-850:Int)+i+t by omega]

set_option maxRecDepth 45000 in
set_option maxHeartbeats 6000000 in
private theorem table (b : Bool) :
    mask b 834 (segment 6497) (segment 6561) 8 8=0 := by
  cases b <;> decide +kernel

theorem all (r : Nat → Int) (path : Inside r) (b : Bool) :
    Sees r off b := by
  apply coverage path edge ⟨[],Ring.miss,rfl⟩ split15 split16 _ b
  intro l u v
  have m := segment_ok [false] (by decide)
  have n := segment_ok [true] (by decide)
  rw [show 32*launch 0 [false]+1=6497 by decide] at m
  rw [show 32*launch 0 [true]+1=6561 by decide] at n
  exact strip (T:=8) (W:=834) (L:=850) path.walk (by omega) (by omega)
    m n ⟨_,single,rfl⟩ ⟨_,one,rfl⟩ (table v)

theorem noCell (r : Nat → Int) (path : Inside r) (b : Bool) :
    ¬(∀ w, reports w ↔ ∃ t, run (code.row w) t (r t)=b) := by
  intro f
  obtain ⟨x,⟨w,g,rfl⟩,t,u⟩ := all r path b
  exact g ((f w).mpr ⟨t,u⟩)

end Rule30.Transit.Drift.Hex
