import Rule30.HiddenTileOakVeto

/-! The same recurrence, with the single occupied result changed
to zero, describes every later actual writer and every later pulse. -/
namespace Rule30.HiddenTile.Oak
open Fir (view)
open Alder (change)
open Ash (period)
open Two.Feedback.Five

def updated (m : Menu) (s : Bool) (k : Nat) : Nat → Bool
  | 0 => s
  | i+1 => if i=k then false else (m i).use (updated m s k i)

variable {x : Row} {m : Menu} {k d j t i : Nat}

theorem localOrbit (x : Row) (k d j i t : Nat) (p : i≠k)
    (c : Strike d j) (l : t≤period) :
    edit x k d j (period*i+t)=run (edit x k d j (period*i)) t := by
  have := c.early
  rcases Nat.lt_or_gt_of_ne p with a|a
  · rw [edit,change,if_pos (by unfold period at *;omega),change,
      if_pos (by unfold period;omega),run_add]
  exact Pine.afterEdit _ _ _ (by unfold period;omega) _ _

theorem exitOrbit (x : Row) (k d j i t : Nat) (c : Strike d j) (l : t≤140037) :
    edit x k d j (period*i+12967+t)=run (edit x k d j (period*i+12967)) t := by
  by_cases p : i=k
  · exact Pine.afterEdit _ _ _ (by have := c.early;subst i;omega) _ _
  rw [Nat.add_assoc,localOrbit _ _ _ _ _ _ p c (by unfold period;omega),
    localOrbit _ _ _ _ _ _ p c (by decide),run_add]

theorem atHome (x : Row) (k d j i : Nat) (c : Strike d j) :
    drive.exit (exit (edit x k d j) i)=edit x k d j (period*(i+1)) := by
  funext u
  rw [Guarded.Tile.exit,Guarded.after,Rotor.Front.shift,Ruler.frame,duration.1,duration.2,
    exit,Fir.view_run,view,←exitOrbit _ _ _ _ _ _ c (by decide),
    show (-8697:Int)+(u+ -↑(131340:Nat)+↑(140037:Nat))=u by omega,
    show period*i+12967+140037=period*(i+1) by unfold period;omega]

theorem Ready.pass (g : Ready m 0 x) (h : marked x k) (c : Strike d j)
    (a : Ready m i (edit x k d j (period*i)))
    (e : edit x k d j (period*i) 0=updated m (x 0) k i) :
    East m i (exit (edit x k d j) i) (updated m (x 0) k (i+1)) := by
  rw [updated]
  split
  · subst i
    exact g.reset h c
  rename_i p
  rw [exit,localOrbit _ _ _ _ _ _ p c (by decide),←out_eq,←e]
  exact a.emit

theorem Ready.foothold (g : Ready m 0 x) (h : marked x k) (c : Strike d j) (i : Nat) :
    Ready m i (edit x k d j (period*i)) ∧
    edit x k d j (period*i) 0=updated m (x 0) k i := by
  induction i with
  | zero =>
    rw [Nat.mul_zero,edit,change,if_pos (by omega)]
    exact ⟨g,rfl⟩
  | succ i ih =>
    have v := (g.pass h c ih.1 ih.2).returned
    rwa [atHome _ _ _ _ _ c] at v

theorem Ready.veto (g : Ready m 0 x) (h : marked x k) (c : Strike d j) :
    Signals (edit x k d j) (fun i => updated m (x 0) k (i+1)) := by
  intro i t l
  have q := g.foothold h c i
  have v := (g.pass h c q.1 q.2).wave l
  rwa [exit,Fir.view_run,view,←exitOrbit _ _ _ _ _ _ c (by omega)] at v

theorem Ready.later (g : Ready m 0 x) (h : marked x k) (c : Strike d j) (l : k<i) :
    Spruce.Window (Oak.window (edit x k d j (period*i))) (updated m (x 0) k (i+1)) := by
  have q := g.foothold h c i
  rw [updated,if_neg (by omega),←q.2]
  exact q.1.window

theorem cold (n i : Nat) : updated (once n) false n i=false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [updated]
    split
    · rfl
    rename_i p
    simp [once,p,ih,toggle_use]

theorem silent (n : Nat) (c : Strike d j) :
    Signals (edit (launchAt n) n d j) (fun _ => false) ∧
    ∀i,n<i → Spruce.Window (window (edit (launchAt n) n d j (period*i))) false := by
  have q := (initial n).1
  have h := (reached n n).mpr (by omega)
  constructor
  · have v := q.veto h c
    simp only [(initial n).2,cold] at v
    exact v
  intro i l
  have v := q.later h c l
  rwa [(initial n).2,cold] at v

end Rule30.HiddenTile.Oak
