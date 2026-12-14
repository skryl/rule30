import Rule30.CompassTurnRetain

/-!
A comparison can change one completed output. It changes a later
scan and the adjacent XOR on the actual Rule 30 run from the edited
row. No assumption on the remaining, lower cells is needed.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (index)
open Ruler (frame)
open HeadContact (Reaches Stops reaches_iff stops_iff)

def flip (x : Row) (r : Int) : Row := fun i => if i=r then !(x r) else x i

theorem isolated (x : Row) (r : Int) :
    flip x r r=(!x r) ∧ ∀ i, i≠r → flip x r i=x i := by
  refine ⟨by simp [flip],?_⟩
  intro i h
  exact if_neg h

theorem contrast (x : Row) (r : Int) (t : Nat) :
    Rightmost (frame (flip x r) t) (frame x t) r := by
  have a := isolated x r
  exact Ruler.front ⟨by rw [a.1];simp,fun i h => a.2 i (by omega)⟩ t

namespace Panel
variable (q : Panel)

/-- A physical stop or continuation and the associated XOR on
the immediately adjacent ray. -/
def Contact (x : Row) (j : Nat) (b : Bool) : Prop :=
  let r := q.tap j
  x r=b ∧ Reaches x q.source (q.distance j) ∧
    (Stops x q.source (q.distance j) ↔ b=true) ∧
    (Reaches x q.source (q.distance j+1) ↔ b=false) ∧
    frame x 1 (r-1)=(x (r-1) ^^ b)

theorem contact {n j : Nat} (h : j≤index n) (x : Row)
    (a : ∀ i>q.tap j, x i=q.entry n i) :
    q.Contact x j (x (q.tap j)) := by
  have v : j≤index (stretch n) := by rw [←(scaled (rfl : index n=_)).1];exact h
  obtain ⟨m,e⟩ := (Gray.reached _ _).mpr v
  have p := (q.carry (Nat.le_refl _) e).1
  obtain ⟨u,f,g⟩ := q.geometry j
  rw [g] at p
  have src : x q.source=true := (a _ p.order).trans p.first
  have gap (i : Int) (lo : q.tap j<i) (hi : i<q.source) : x i=false :=
    (a _ lo).trans (p.gap _ lo hi)
  have reach : Reaches x q.source (q.distance j) :=
    (reaches_iff src).mpr (fun i lo hi => gap i (by omega) hi)
  refine ⟨rfl,reach,?_,?_,?_⟩
  · rw [stops_iff src u,←reaches_iff src,and_iff_right reach,f]
  · rw [reaches_iff src]
    constructor
    · intro c
      exact c _ (show q.source-↑(q.distance j+1:Nat)<q.tap j by omega) p.order
    intro low i lo hi
    by_cases r : i=q.tap j
    · rw [r];exact low
    change q.source-↑(q.distance j+1:Nat)<i at lo
    exact gap i (by omega) hi
  have z := q.positions
  have w := q.limit.1
  have b := q.below j
  have l : q.tap j+1<q.source := by rw [←g];unfold Tally.Board.pulse;omega
  rw [Pulse.update,Ruler.origin,Int.sub_add_cancel,show q.tap j-1+2=q.tap j+1 by omega,
    gap _ (by omega) l,Bool.or_false]

theorem diagnostic {n j : Nat} (h : j≤index n) {x : Row} {t : Nat}
    (a : frame x t=q.entry n) :
    let z := frame (flip x (q.tap j)) t
    let v := q.entry n (q.tap j)
    q.Contact (q.entry n) j v ∧ q.Contact z j (!v) ∧
      ∀ i>q.tap j, z i=q.entry n i := by
  have c := contrast x (q.tap j) t
  rw [a] at c
  have e := q.contact h _ c.2
  rw [Bool.eq_not_of_ne c.1] at e
  exact ⟨q.contact h _ (fun _ _ => rfl),e,c.2⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.Turn
