import Rule30.HiddenTileFirQueue
import Rule30.CompassBellCrestPivotPortRoute

/-! Feed a stored generated Queue mark to arbitrarily many literal
choices and a stationary terminal lookup. The clock region is long
enough to exclude alarm words during the entire Queue execution. -/
namespace Rule30.HiddenTile.Fir
open Difference.Pivot
open Difference.Pivot.Port (Card applyAll duration origin contact)
open Restart (under Past base)

def width (k : Nat) := 5418+8*k
def offset (k : Nat) := origin (width k) k-1
def date (k : Nat) := contact (width k) (4852+duration k)
def size (k : Nat) := date k+3

def Set (x : Row) (a b l r : Bool) (cs : List Card) :=
  Ready (view x (offset cs.length)) a b
    (view (Port.chain l r (width cs.length) cs) (offset cs.length))

def attach (a b : Bool) (h : Int) (y : Row) : Row := fun i =>
  if i<h-4850 then under clock h 4850 (tail h y) i else Reed.start a b (i-h)

variable {x y : Row} {a b l r : Bool} {cs : List Card} {h : Int}

theorem attach_view (a b : Bool) (h : Int) (y : Row) :
    view (attach a b h y) h=source a b (view y h) := by
  have u : tail 0 (view y h)=view (tail h y) h := by
    funext i
    rw [tail,view,tail,view_under,Int.zero_add]
    split
    · rw [if_pos (by omega),view]
    rw [if_neg (by omega)]
  funext i
  rw [view,attach,source,u,view_under,Int.add_zero,view,show h+i-h=i by omega]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem west (g : Past y (Restart.base (Port.extent (width cs.length) (duration cs.length)))) :
    Past (attach a b (offset cs.length) y) (Restart.base (size cs.length)) := by
  let q := Restart.base (Port.extent (width cs.length) (duration cs.length))
  have m : q<offset cs.length-2 := by
    unfold q Restart.base offset origin Port.port Port.center
    omega
  have u : Past (tail (offset cs.length) y) (q-4*↑(2:Nat)) := by
    intro i hi
    rw [tail,if_pos (by omega)]
    exact g.underneath (j:=offset cs.length+1) (by unfold q at m;omega) (fun _ => 1) 2 i hi
  have z : Restart.base (size cs.length)=q-4*↑(2:Nat)-4*↑(4850:Nat) := by
    unfold q size date Restart.base Port.extent contact
    omega
  intro i hi
  rw [z] at hi
  rw [attach,if_pos (by omega)]
  exact u.underneath (j:=offset cs.length) (by omega) clock 4850 i hi

theorem Output.state {s : Bool} (g : Output (view x (offset cs.length)) s
    (view (Port.chain l r (width cs.length) cs) (offset cs.length))) :
    Port.State x l r (width cs.length) s cs := by
  constructor
  · simpa only [view,offset,Int.sub_add_cancel] using g.1
  intro i hi
  have p := g.2 (i-offset cs.length) (by unfold offset;omega)
  simpa only [view,show offset cs.length+(i-offset cs.length)=i by omega] using p

theorem Set.delivered (g : Set x a b l r cs) :
    Port.State (run x 4852) l r (width cs.length) b cs := by
  have p := Ready.output g
  rw [view_run] at p
  exact p.state

theorem margin (k : Nat) : 11*(4852+duration k+69)+40≤10*width k := by
  unfold width duration
  omega

theorem Set.result (g : Set x a b l r cs) :
    Outcome x 0 (answer l r (applyAll b cs))
      (date cs.length+due l r (applyAll b cs) false) := by
  have z := g.delivered.finish
  rw [←run_add,←Nat.add_assoc] at z
  exact z.alarm (margin _)

theorem Set.accept (g : Set x a b l r cs) :
    detector.eventually x ↔ answer l r (applyAll b cs)=true :=
  outcome g.result

theorem Set.before {t : Nat} (g : Set x a b l r cs) (p : t<date cs.length) :
    ¬detector.fires (run x t) :=
  g.result.1 t (by omega) (by omega)

theorem Set.choices (g : Set x a b l r cs) :
    let y := run x (date cs.length)
    y (-28)=(!l) ∧ y (-21)=r ∧ y (-9)=applyAll b cs := by
  have z := g.delivered.literal (by unfold width;omega)
  dsimp only at z ⊢
  rw [←run_add,show 4852+contact (width cs.length) (duration cs.length)=date cs.length by
    unfold date contact;omega] at z
  exact z

theorem stages (as cs : List Card) (g : Set x a b l r (as++cs)) :
    Port.State (run x (4852+duration as.length)) l r
      (width (as++cs).length) (applyAll b as) cs := by
  rw [run_add]
  exact Port.across _ g.delivered

end Rule30.HiddenTile.Fir
