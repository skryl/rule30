import Rule30.HiddenTileYewBand

/-! A chain of complete raw singleton jobs. The delay and next
choice both depend on the generated head. The initializer has
no selector argument. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card paint)
open Rotor.Front.Pair.Compass (stock)
open Fir (view)
open Ruler (frame)
open Oak (Strike window)

def gap (w : Nat) := 3*2^w-3
def span : Nat → Nat
  | 0 => 0
  | d+1 => width (gap (span d)) (span d)
def plan : List Card → Row
  | [] => fun _ => false
  | c::cs => panel c (fixed (gap (span cs.length)) (plan cs))
def State (x : Row) (s : Bool) (cs : List Card) :=
  x 0=s ∧ ∀i,-↑(span cs.length)≤i → i<0 → x i=plan cs i
def index (cs : List Card) := gap (span cs.length)
def Listen (z : Row) (n : Nat) (u : Nat) :=
  frame z u (ray n)≠stock (63+u) (ray n) ∧
  ∀v<u,frame z v (ray n)=stock (63+v) (ray n)

variable {x z : Row} {c : Card} {cs : List Card} {s b : Bool} {t n d j : Nat}

theorem index.ready (cs : List Card) : 2^span cs.length ∣ index cs+3 := by
  have a : 0<2^span cs.length := Nat.pow_pos (by decide)
  exact ⟨3,by unfold index gap;omega⟩

theorem plan.top (cs : List Card) : plan cs (-1)=false := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    rw [plan,panel,paint,if_neg (by omega)]
    obtain ⟨a,b⟩ := c
    cases a <;> cases b <;> decide

theorem Armed.next (g : Armed z b (index cs) (span cs.length) (plan cs)) :
    State (dock z (index cs) b) (!b) cs := by
  refine ⟨g.arrive.1,?_⟩
  intro i l h
  by_cases p : i= -1
  · rw [p,g.arrive.2.1,plan.top]
  exact g.contents (index.ready cs) i (by omega) (by omega)

theorem Clasp.listens (g : Clasp z (ray n) b 63 (delay n b)) :
    Listen z n t ↔ t=delay n b := by
  constructor
  · intro h
    by_cases l : t≤delay n b
    · exact (first g l).mp h.1
    exact False.elim (((first g (Nat.le_refl _)).mpr rfl) (h.2 _ (by omega)))
  rintro rfl
  refine ⟨(first g (Nat.le_refl _)).mpr rfl,?_⟩
  intro v l
  exact Classical.byContradiction (fun h => by have := (first g (by omega)).mp h;omega)

theorem State.loaded (g : State x s (c::cs)) :
    Loaded x s c (index cs) (span cs.length) (plan cs) := by
  rw [State,List.length_cons,span,plan] at g
  exact g

theorem State.input (g : State x s (c::cs)) : Spruce.Window (Oak.window x) (c.use s) :=
  g.loaded.window

theorem State.contacts (g : State x s (c::cs)) :
    (Cedar.occupied (Oak.window x) ↔ c.use s=true) ∧
    (Listen (outlet x) (index cs) t ↔ t=delay (index cs) (c.use s)) :=
  ⟨g.loaded.fires,g.loaded.sends.clasp.listens⟩

theorem State.restart (g : State x s (c::cs)) :
    State (dock (outlet x) (index cs) (c.use s)) (!(c.use s)) cs :=
  g.loaded.sends.next

theorem State.veto (g : State x s (c::cs)) (a : Cedar.occupied (Oak.window x)) (h : Strike d j) :
    (Listen (cancel x d j) (index cs) t ↔ t=delay (index cs) false) ∧
    State (dock (cancel x d j) (index cs) false) true cs := by
  have z := g.loaded.canceled (g.loaded.fires.mp a) h
  exact ⟨z.clasp.listens,z.next⟩

end Rule30.HiddenTile.Yew
