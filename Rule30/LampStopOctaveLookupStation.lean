import Rule30.LampStopOctaveLookupPath
import Rule30.GridRevisitPhaseDelayShield
import Rule30.LampStopOctaveRoute

/-!
A generated Octave bit drives the signed route. At every selected entry
the same ordinary orbit gives both a first stationary report and a live
register for its continuation. The guard covers the elapsed Octave run.
-/
namespace Rule30.LampStop.Octave.Lookup
open Grid.Revisit.PhaseCounter.Delay
open HiddenFollow.Phase
open Wander (Cmd space time value code Live)
open Tally (Placed mark)
open Ruler (frame)

def pin (d : Bool) : Fin 8 := if d then 0 else 1
def port (P : Nat) (u : List Stage) : Int := 161+612*↑(P+1:Nat)+stations u
def path (P : Nat) (v u : List Stage) (d : Bool) :=
  Shield.guard (P+1)++trail v u d
def date (P : Nat) (v u : List Stage) (d : Bool) := P+(514+time d (path P v u d))
def Active (x : Row) (u : List Stage) (d : Bool) :=
  ∃w,Live x (stations u-519) d (program u++w)

theorem guard_flight (d : Bool) (n : Nat) : Flight d (Shield.guard n) (612*↑n) d := by
  induction n with
  | zero => exact Flight.empty d
  | succ n ih =>
    have a : Flight d [.bare,.bare] 612 d := by cases d <;> exact ⟨rfl,rfl⟩
    exact (a.next ih).move (by omega)

theorem distance (P : Nat) (v u : List Stage) (d : Bool) :
    Flight d (path P v u d) (port P (v++u)-161-stations u) (compute v d) :=
  ((guard_flight d (P+1)).next (travel v u d)).move (by unfold port;omega)

variable {j i : Int} {P : Nat} {x : Row} {v u : List Cmd} {d : Bool}

private theorem frontier (w : Placed x j 4 (code (v++u)++[.sample])) :
    Placed x j 4 (code v++[.sample]) := by
  rw [(Wander.algebra true v u).2.2.2.2.1,List.append_assoc,Wander.rotate u,
    show Tally.Section.sample::Wander.remain u=[.sample]++Wander.remain u by rfl,
    ←List.append_assoc] at w
  exact Wander.take w

theorem passage (h : Edge x j .a (pin d))
    (w : Placed x j 4 (code (v++u)++[.sample])) (l : i+16<j)
    (a : ↑(space v)-↑(time d v)=j-161-i) :
    Path.Report x i (514+time d v) (value d v) ∧
    Live (run x (514+time d v)) (i-519) (value d v) u := by
  have b : Tap.value (Lane.a.state (pin d))=d := by cases d <;> rfl
  have c : Lane.a.offset (pin d)+mark (Lane.a.state (pin d))=514 := by cases d <;> rfl
  have y := Wander.enter w h
  rw [b,c] at y
  have r := y.go (u:=v)
  rw [←Ruler.add] at r
  have z := r.physical
  rw [show j-1194-↑(space v)+↑(514+time d v:Nat)=i-519 by omega] at z
  refine ⟨?_,z⟩
  have e := Wander.station h (frontier w) (r:=514+time d v) (by rw [c,b]) (by omega) l
  rwa [b] at e

theorem report (v u : List Stage) (h : Edge (run x P) (port P (v++u)) .a (pin d))
    (w : ∀r,r<port P (v++u) → run x P r=Shield.shield (port P (v++u)) P (program (v++u)) r) :
    Path.Report x (stations u) (date P v u d) (compute v d) ∧
    Active (run x (date P v u d)) u (compute v d) := by
  have f := distance P v u d
  have a : Placed (run x P) (port P (v++u)) 4
      (code (Shield.guard (P+1)++program (v++u))++[.sample]) :=
    (Shield.installed _ _ _).congr (fun r l => (w r l).symm)
  have s : stations u+16+↑(200*P:Nat)<port P (v++u) := by
    have e := before v u
    unfold port
    omega
  obtain ⟨z,e⟩ := split_program v u d
  rw [e,←List.append_assoc] at a
  obtain ⟨g,k⟩ := passage h a (i:=stations u) (by omega) f.distance
  rw [show Shield.guard (P+1)++trail v u d=path P v u d by rfl,f.result,←run_add] at k
  rw [show Shield.guard (P+1)++trail v u d=path P v u d by rfl,f.result] at g
  obtain ⟨early,now,raw⟩ := g
  rw [←run_add] at now raw
  refine ⟨⟨?_,now,raw⟩,z,k⟩
  intro t l b
  by_cases c : t<P
  · exact Shield.early w s t c b
  have r := early (t-P) (by unfold date at l;omega) b
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at r

end Rule30.LampStop.Octave.Lookup
