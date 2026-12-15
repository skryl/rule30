import Rule30.HiddenTileYewDock

/-! Use a finite western continuation below an ordinary Elm job.
Both its initial and generated apertures are included. -/
namespace Rule30.HiddenTile.Yew
open Fir (view)
open Difference.Pivot.Port (Card paint Prepared)
open Routing.Op (LeftEq)
open Ruler (frame)
open Elm (payload length seed profile)
open Oak (front window Strike)

def panel (c : Card) (r : Row) := paint 0 c (view (Cedar.prepare 0 false (view r 8688)) 7)
def outlet (x : Row) := view (run x 12965) (-8695)
def Entry (x : Row) (s : Bool) (c : Card) (r : Row) :=
  x 0=s ∧ LeftEq x (panel c r)

variable {x y r : Row} {s b : Bool} {c : Card} {d j : Nat}

theorem Entry.ready (g : Entry x s c r) :
    Cedar.Ready (Ash.arrive (front x)) (c.use s) (view r (-1)) := by
  have p : Prepared x 0 s c (view (Cedar.prepare 0 false (view r 8688)) 7) := g
  have a := p.next
  have v : Cedar.Entry (front x) 0 (c.use s) false (view r 8688) := by
    refine ⟨a.1,?_⟩
    intro i hi
    rw [front,view,a.2 _ (by omega),view,show (7:Int)+(-7+i)=i by omega]
  have q := v.ready
  have f : view (view r 8688) (0-8689)=view r (-1) := by
    funext i
    rw [view,view,view]
    congr 1;omega
  rwa [Bool.xor_false,f] at q

private theorem docked (p : Strip x (-1) (length b+5) (seed b))
    (q : Fir.Output (run x 3) b (view r (-1))) :
    let z := view (run x 3) 1
    LeftEq z r ∧ Strip z 0 (length b) (payload b) := by
  have f : Strip (frame x 0) (-1) (length b+5) (seed b) := by rwa [Ruler.origin]
  have z := f.next.next.next
  constructor
  · intro i l
    rw [view,q.2 _ (by omega),view,show -1+(1+i)=i by omega]
  intro i l
  by_cases e : i=0
  · rw [view,e,Int.natCast_zero,Int.add_zero,Int.add_zero,q.1]
    cases b <;> decide
  have a := z (i-1) (by omega)
  rw [frame,show (-1:Int)+↑(i-1:Nat)+↑(0+1+1+1:Nat)=1+(0+↑i) by omega] at a
  rw [view,a]
  exact (by decide +kernel : ∀ c,∀v : Fin (length c),v.val≠0 →
    (tick (tick (tick (seed c)))).testBit (v.val-1)=(payload c).testBit v.val)
      b ⟨i,l⟩ e

theorem Entry.emits (g : Entry x s c r) :
    LeftEq (outlet x) r ∧ Strip (outlet x) 0 (length (c.use s)) (payload (c.use s)) := by
  have a := g.ready
  have p := profile (x:=run (Ash.arrive (front x)) 4320) (Cedar.stored (c.use s)).2
    (fun i l h => a.agree _ _ (by omega) (by omega))
  have q := a.output
  rw [show (4323:Nat)=4320+3 from rfl,run_add] at q
  have z := docked p q
  rw [←run_add,Elm.arrive,Fir.view_run,←run_add] at z
  have e : view (view (run x (8642+(4320+3))) (-8696)) 1=outlet x := by
    funext i;rw [view,view,outlet,view];congr 1;omega
  rwa [e] at z

theorem Entry.canceled (g : Entry x s c r) (l : c.use s=true) (h : Strike d j) :
    let z := Ash.arrive (front x)
    let out := view (Reed.history z d j 4323) 1
    LeftEq out r ∧ Strip out 0 (length false) (payload false) := by
  have a := g.ready
  rw [l] at a
  let z := Ash.arrive (front x)
  have p := profile (x:=Reed.history z d j 4320) h.stored.2 (by
    intro i l u
    apply Birch.editCone
    intro k v w
    rw [show z=Ash.arrive (front x) by rfl,a _ (by omega),Cedar.source,if_neg (by omega)])
  have q := a.edited (by have := h.early;omega : d≤4320) h.stored
  dsimp only
  rw [show (4323:Nat)=4320+3 from rfl,Birch.editResume _ _ _ _ _ (by have := h.early;omega)] at q ⊢
  exact docked p q

end Rule30.HiddenTile.Yew
