import Rule30.HiddenTileYewRack

/-! A final occupied job can read the older generated bit in
one ordinary cell. Suppressing the old or new occupied contact
reverses that result, while the newer writer ignores the old bit. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card)
open Ruler (frame)
open Oak (Strike)

def signal (x : Row) (i : Int) := frame (outlet x) (reach i) i
def cut (x : Row) (i : Int) (d k : Nat) := frame (cancel x d k) (reach i) i

variable {x : Row} {b : Bool} {q : Card} {cs : List Bool} {d k : Nat}

theorem Ready.raw (g : Ready x q []) :
    Spruce.Window (Oak.window x) (q.use (x 0)) ∧
    (Cedar.occupied (Oak.window x) ↔ q.use (x 0)=true) := by
  have h := (recover g.last).ready.window
  exact ⟨h,(Cedar.transcript h 0).2.2.2.2.2⟩

theorem Ready.xor (g : Ready x q (b::cs)) (h : Full cs) :
    let y := collect x (b::cs)
    signal y (rack q cs)=((!b) ^^ q.use (y 0) ^^ reverse (rack q cs)) :=
  (g.bit h).xor (rack.low ..) (recover g.done.last).emits.2

theorem Ready.vetoLast (g : Ready x q (b::cs)) (h : Full cs)
    (l : Cedar.occupied (Oak.window (collect x (b::cs)))) (a : Strike d k) :
    let y := collect x (b::cs)
    cut y (rack q cs) d k=(!signal y (rack q cs)) := by
  let y := collect x (b::cs)
  have p := g.done.raw.2.mp l
  have u := (recover g.done.last).canceled p a
  have z := g.bit h
  have e : Stored (cancel y d k) (rack q cs) (!b) := by
    refine ⟨(u.1 _ (by have := rack.low q cs;omega)).trans z.1,?_⟩
    exact fun i f q => (u.1 i q).trans (z.2 i f q)
  dsimp only
  rw [cut,e.xor (rack.low ..) u.2,g.xor h,p]
  simp

theorem Ready.vetoOld (g : Ready x (stamp true) (true::cs)) (h : Full cs) (a : Strike d k) :
    let y := dock (cancel x d k) (loc cs) false
    let v := collect y cs
    Cedar.occupied (Oak.window v) ∧
    signal v (rack (stamp true) cs)=(!signal (collect x (true::cs)) (rack (stamp true) cs)) := by
  obtain ⟨r,e⟩ := g.changed a
  let y := dock (cancel x d k) (loc cs) false
  have l : address (stamp true) cs< -21660 := by
    have := rack.low (stamp true) cs
    unfold rack at this
    omega
  have t := e.release l r.done.last
  have u := g.empty h
  have f : Stored (outlet (collect y cs)) (rack (stamp true) cs) true := by
    refine ⟨?_,fun i p q => (t.2.2 i p q).symm.trans (u.2 _ p q)⟩
    exact (by decide : ∀a b : Bool,a=false → a≠b → b=true) _ _ u.1 t.2.1
  refine ⟨r.done.raw.2.mpr (stamp.use ..),?_⟩
  dsimp only
  rw [signal,f.xor (rack.low ..) (recover r.done.last).emits.2,g.xor h,stamp.use,stamp.use]
  simp

end Rule30.HiddenTile.Yew
