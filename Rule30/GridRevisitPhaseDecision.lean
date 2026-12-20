import Rule30.GridRevisitPhaseCircuit

/-!
The ordinary orbit reports the running disjunction in one cell.
At any split of the input, a diagnostic overwriting that cell
makes the final all-time alarm depend on the replacement and the
remaining instructions. No earlier operands need to be installed
again and the diagnostic leaves every other cell untouched.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fold
open HiddenFollow.Phase
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open Bridge (Arrival)
open Ruler (frame)

def stamp (u : List Bool) := 1909+duration u
def edge (u v : List Bool) := port (u++v).length-1194-↑(width u)+↑(stamp u)
def tap (u v : List Bool) := edge u v+519
def edited (a b c f : Bool) (u v : List Bool) (d : Bool) :=
  put (run (row a b c f (u++v)) (stamp u)) (tap u v) d

variable (a b c f : Bool) (u v : List Bool)

theorem entered :
    Live (run (row a b c f (u++v)) (stamp u)) (edge u v)
      (result (seed a b c) u) (code v++suffix f (u++v)) := by
  have h := (loaded a b c f (u++v)).2
  rw [program,code_append,List.append_assoc] at h
  have z := (boot (launch a b c f (u++v)) h).follow u
  rw [←Ruler.add] at z
  exact z.physical

theorem report :
    run (row a b c f (u++v)) (stamp u) (tap u v)=result (seed a b c) u :=
  (entered a b c f u v).1.raw

theorem update (b' : Bool) :
    let x := row a b c f (u++b'::v)
    run x (stamp (u++[b'])) (tap (u++[b']) v)=
      (run x (stamp u) (tap u (b'::v)) || b') := by
  have y := report a b c f (u++[b']) v
  rw [List.append_assoc,List.singleton_append] at y
  dsimp only
  rw [y,report]
  simp [result,Bool.or_assoc]

theorem length_suffix :
    (suffix f u).length=6+2*u.length := by
  have w : (gate f).length=5 := by cases f <;> decide
  rw [suffix,List.length_append,w,(lengths u).2.1]
  omega

theorem period : (duration u+26*u.length)%34=0 := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [duration,List.length_cons]
    cases b <;> simp [step] <;> omega

theorem room :
    edge u v-↑(distance (code v++suffix f (u++v)))=
      Dock.seam (deadline (u++v).length)+↑(stamp u) := by
  have z := (shape f (u++v)).1
  rw [program,distance,code_append,distance_append,distance_append,
    show span true=1194 by rfl] at z
  rw [distance_append]
  unfold edge port width
  omega

theorem budget :
    duration v+4713+extra (u++v)+stamp u=deadline (u++v).length := by
  have e := (lengths (u++v)).2.2.2
  rw [duration_append] at e
  unfold stamp deadline
  omega

theorem active (d : Bool) :
    Arrival (edited a b c f u v d)
      (Dock.seam (deadline (u++v).length)+↑(stamp u)) (phase (u++v).length+stamp u) .low
      (duration v+4713+extra (u++v)+34*(!(accepts d f v)).toNat) := by
  have z := (entered a b c f u v).write d
  have g := z.depart.go z.2
  obtain ⟨h,t⟩ := cost d f v (u++v)
  rw [room,h,t,List.length_append (as:=code v),length_suffix,(lengths v).1] at g
  have e : (531+13*(2*v.length+(6+2*(u++v).length)))%34=
      (phase (u++v).length+stamp u)%34 := by
    have := period u
    unfold phase stamp
    rw [List.length_append]
    omega
  refine ⟨fun k l => (g.1 k l).rephase (by omega),g.2.1,?_⟩
  have := g.2.2
  omega

theorem diagnostic (d : Bool) (s : Nat) :
    detector.fires (run (edited a b c f u v d) s) ↔
      s+stamp u=date (u++v).length ∧ accepts d f v=true := by
  have g := arrival a b c f (u++v)
  have w := active a b c f u v d
  have t := budget u v
  have before : ∀i,i<Dock.seam (deadline (u++v).length)+↑(stamp u) →
      edited a b c f u v d i=run (row a b c f (u++v)) (stamp u) i := by
    intro i l
    have := room f u v
    rw [edited,put,if_neg (by unfold tap;omega)]
  rw [Sentry.resume (by omega : stamp u≤deadline (u++v).length)
    (west a b c f (u++v)) (fun i h => g.1 i (by omega)) before w.1 w.2.1 (by omega)
    (align (u++v).length)]
  unfold date
  rw [List.length_append] at t
  cases accepts d f v <;> simp <;> omega

theorem propagate (d : Bool) (w : List Bool) :
    run (edited a b c f u (v++w) d) (duration v) (tap (u++v) w)=result d v := by
  have z := (entered a b c f u (v++w)).write d
  rw [code_append,List.append_assoc] at z
  have y := (z.follow v).1.raw
  rw [frame,show edge u (v++w)-↑(width v)+519+↑(duration v)=tap (u++v) w by
    unfold tap edge stamp
    rw [List.append_assoc,width_append,duration_append]
    omega] at y
  exact y

theorem controls (d : Bool) :
    detector.eventually (edited a b c f u v d) ↔ accepts d f v=true := by
  constructor
  · rintro ⟨s,h⟩;exact ((diagnostic _ _ _ _ _ _ _ s).mp h).2
  intro h
  have l : deadline (u++v).length≤date (u++v).length := by
    unfold date Dock.date HiddenTile.Turn.report
    omega
  have := budget u v
  exact ⟨date (u++v).length-stamp u,(diagnostic _ _ _ _ _ _ _ _).mpr ⟨by omega,h⟩⟩

end Rule30.Grid.Revisit.PhaseCounter.Fold
