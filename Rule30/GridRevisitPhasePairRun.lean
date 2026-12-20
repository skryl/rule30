import Rule30.GridRevisitPhasePairAlarm

/-!
At every zero instruction, two adjacent cells determine all later
behavior relevant to the fixed alarm. A zero instruction is a hold.
On an ordinary run the left pin is one, the right pin carries D.
The diagnostic assigning both cells gives the full implication table.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Pair.Run
open HiddenFollow.Phase
open HiddenTile.Register (detector)
open Fold (stamp edge tap result code suffix)
open Bridge (Arrival)

def words (u v : List Bool) := u++false::v
def instant (u : List Bool) := stamp u+655
def start (u v : List Bool) := edge u (false::v)-539
def edited (a b c f : Bool) (u v : List Bool) (x y : Bool) :=
  assign (run (Fold.row a b c f (words u v)) (instant u)) (start u v) x y

variable (a b c f : Bool) (u v : List Bool) (x y : Bool)

theorem pair :
    Ready (run (Fold.row a b c f (words u v)) (instant u)) (start u v)
      true (result (Fold.seed a b c) u) (code v++suffix f (words u v)) := by
  have r := Fold.entered a b c f u (false::v)
  rw [code,List.cons_append,List.cons_append,Bool.not_false] at r
  have g := (enter r).physical
  rw [←run_add,show edge u (false::v)-1194+↑(655:Nat)=start u v by unfold start;omega] at g
  exact g

theorem pins :
    let z := Fold.row a b c f (words u v)
    let i := tap u (false::v)
    run z (instant u) (i-228)=true ∧ run z (instant u) (i-227)=run z (stamp u) i := by
  have g := (pair a b c f u v).raw
  rw [show start u v+830=tap u (false::v)-228 by unfold start tap;omega,
      show start u v+831=tap u (false::v)-227 by unfold start tap;omega] at g
  dsimp only [words]
  rw [Fold.report]
  exact g

theorem output :
    run (edited a b c f u v x y) 1121 (tap (u++[false]) v)=gate x y := by
  have g := (pair a b c f u v).control x y
  have e : tap (u++[false]) v=start u v+446 := by
    unfold tap start edge stamp
    rw [List.append_assoc,List.singleton_append,Fold.width_append,Fold.duration_append,
      show Fold.width [false]=2388 by decide,show Fold.duration [false]=1776 by decide]
    omega
  rw [e]
  exact g

theorem room :
    start u v-↑(distance (true::(code v++suffix f (words u v))))=
      Dock.seam (Fold.deadline (words u v).length)+↑(instant u) := by
  have h := Fold.room f u (false::v)
  rw [code,List.cons_append,List.cons_append,Bool.not_false,distance,
    show span true=1194 by rfl] at h
  unfold start words instant
  omega

theorem budget :
    1121+Fold.duration v+4713+Fold.extra (words u v)+instant u=
      Fold.deadline (words u v).length := by
  have h := Fold.budget u (false::v)
  rw [Fold.duration,show Fold.step false=1776 by decide] at h
  unfold words instant
  omega

theorem active :
    let n := (words u v).length
    Arrival (edited a b c f u v x y) (Dock.seam (Fold.deadline n)+↑(instant u))
      (Fold.phase n+instant u) .low
      (1121+Fold.duration v+4713+Fold.extra (words u v)+34*(!(Fold.accepts (gate x y) f v)).toNat) := by
  have g := ((pair a b c f u v).write x y).arrival f v (words u v)
  dsimp only at g
  rw [room,List.length_cons,List.length_append (as:=code v),Fold.length_suffix,(Fold.lengths v).1] at g
  have e : (1199+13*(2*v.length+(6+2*(words u v).length)+1))%34=
      (Fold.phase (words u v).length+instant u)%34 := by
    have := Fold.period u
    unfold Fold.phase instant stamp words
    rw [List.length_append,List.length_cons]
    omega
  refine ⟨fun k l => (g.1 k l).rephase (by omega),g.2.1,?_⟩
  have := g.2.2
  omega

theorem diagnostic (s : Nat) :
    detector.fires (run (edited a b c f u v x y) s) ↔
      s+instant u=Fold.date (words u v).length ∧ Fold.accepts (gate x y) f v=true := by
  have g := Fold.arrival a b c f (words u v)
  have w := active a b c f u v x y
  have t := budget u v
  have before : ∀i,i<Dock.seam (Fold.deadline (words u v).length)+↑(instant u) →
      edited a b c f u v x y i=run (Fold.row a b c f (words u v)) (instant u) i := by
    intro i l
    have := room f u v
    rw [edited,assign,HiddenTile.Relay.put,HiddenTile.Relay.put,if_neg (by omega),if_neg (by omega)]
  rw [Sentry.resume (by omega : instant u≤Fold.deadline (words u v).length)
    (Fold.west a b c f (words u v)) (fun i h => g.1 i (by omega)) before w.1 w.2.1 (by omega)
    (Fold.align (words u v).length)]
  unfold Fold.date
  cases Fold.accepts (gate x y) f v <;> simp <;> omega

theorem controls :
    detector.eventually (edited a b c f u v x y) ↔ Fold.accepts (gate x y) f v=true := by
  constructor
  · rintro ⟨s,h⟩;exact ((diagnostic _ _ _ _ _ _ _ _ s).mp h).2
  intro h
  have l : Fold.deadline (words u v).length≤Fold.date (words u v).length := by
    unfold Fold.date Dock.date HiddenTile.Turn.report
    omega
  have := budget u v
  exact ⟨Fold.date (words u v).length-instant u,
    (diagnostic _ _ _ _ _ _ _ _ _).mpr ⟨by omega,h⟩⟩

end Rule30.Grid.Revisit.PhaseCounter.Pair.Run
