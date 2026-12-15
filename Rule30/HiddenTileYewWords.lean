import Rule30.HiddenTileYewTap

/-! The whole readout lives on one orbit. Every input list installs
constant data cards followed by a user-supplied final card. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card)
open Fir (view)
open Ruler (frame)
open Oak (Strike)

def collect (x : Row) : List Bool → Row
  | [] => x
  | b::cs => collect (pass x (loc cs) b) cs
def time : List Bool → Nat
  | [] => 0
  | b::cs => ticks (loc cs) b+time cs
def spanRays : List Bool → Nat
  | [] => 0
  | _::cs => stride (loc cs)+spanRays cs
def place (cs : List Bool) : Int := ↑(time cs)-↑(spanRays cs)
def address (q : Card) (cs : List Bool) := tap q cs+↑(spanRays cs)

variable {x y : Row} {b : Bool} {q : Card} {cs : List Bool} {j : Int} {d k : Nat}

theorem orbit (x : Row) (cs : List Bool) :
    collect x cs=view (run x (time cs)) (place cs) := by
  induction cs generalizing x with
  | nil =>
    funext i
    simp [collect,time,place,spanRays,view,run]
  | cons b cs ih =>
    rw [collect,ih,move,Fir.view_run,←run_add,time]
    funext i
    rw [view,view,view,stepBy,place,place,time,spanRays]
    congr 1;omega

theorem Ready.done (g : Ready x q cs) : Ready (collect x cs) q [] := by
  induction cs generalizing x with
  | nil => exact g
  | cons b cs ih => exact ih g.next

theorem Ready.chain (a : Ready x q cs) (f : Ready y q cs)
    (e : Edge x y j) (l : j< -↑(size cs.length)) :
    Edge (collect x cs) (collect y cs) (j+↑(spanRays cs)) ∧
    j+↑(spanRays cs)< -21692 := by
  induction cs generalizing x y j with
  | nil => simpa only [collect,spanRays,Int.natCast_zero,Int.add_zero] using And.intro e l
  | cons b cs ih =>
    obtain ⟨a',l'⟩ := a.keep f e l
    rw [collect,collect,spanRays,Int.natCast_add,←Int.add_assoc]
    exact ih a.next f.next a' l'

theorem Ready.distinct (a : Ready x q (true::cs)) (f : Ready y q (false::cs)) :
    Edge (collect x (true::cs)) (collect y (false::cs)) (address q cs) ∧
    address q cs< -21692 := by
  exact a.next.chain f.next (tap.change a.sends f.sends) (by
    have := (tap.edge q cs).2.1;omega)

theorem Ready.changed (a : Ready x q (true::cs)) (h : Strike d k) :
    let y := dock (cancel x d k) (loc cs) false
    Ready y q cs ∧ Edge (collect x (true::cs)) (collect y cs) (address q cs) := by
  have v := a.loaded.canceled (stamp.use ..) h
  exact ⟨v.resume,(a.next.chain v.resume (tap.change a.sends v) (by
    have := (tap.edge q cs).2.1;omega)).1⟩

theorem Ready.listen (a : Ready x q (b::cs)) (t : Nat) :
    (Listen (outlet x) (loc cs) t ↔ t=delay (loc cs) b) ∧
    (pass x (loc cs) b 0=(!b)) :=
  ⟨a.sends.clasp.listens,a.sends.arrive.1⟩

end Rule30.HiddenTile.Yew
