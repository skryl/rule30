import Rule30.HiddenTileIvyRimStation

/-! A common clock for every sequence of high packets under one
fixed program. The first low packet has an exact divergence time. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older newer)
open Twig (Feed state fill)

def note (f : Feed) (k t : Nat) := run (fill (supply f k) 2) t sensor
def clock (f : Feed) (t : Nat) := note f (t/period) (t%period)
def Beat (r : Nat → Row) (f : Feed) (k : Nat) :=
  ∀t,t<period → r (period*k+t) 0=note f k t
def Break (r : Nat → Row) (f : Feed) (k : Nat) :=
  (∀t,t<mark k → r t 0=clock f t) ∧ r (mark k) 0≠clock f (mark k)
def FirstLoss (r : Nat → Row) (p v : Nat) :=
  (∀t,t<v → r (t+period*p) 0=r t 0) ∧ r (v+period*p) 0≠r v 0

variable {x : Row} {r : Nat → Row} {f : Feed} {i : Slot} {k p t : Nat}

theorem aligned (g : Aligned x f k i) :
    Literal.Stage x i (f k) (supply f (k+1)) := ⟨g.ready.base,g.ready.start.begin⟩

theorem ideal (f : Feed) (k : Nat) :
    Literal.Stage (fill (supply f k) 2) (on false) (f k) (supply f (k+1)) :=
  aligned (Ivy.initial f k 2)

theorem clock.atTurn (f : Feed) (k : Nat) (a : t<period) :
    clock f (period*k+t)=note f k t := by
  rw [clock,Nat.mul_add_div (by decide : 0<period),Nat.div_eq_of_lt a,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt a]

theorem clock.cycle (a : Repeats f 0 p) (t : Nat) :
    clock f (t+period*p)=clock f t := by
  have q : Repeats f (t/period) p := ⟨a.1,fun j _ => a.2 j (by omega)⟩
  rw [clock,clock,Nat.add_mul_div_left _ _ (by decide : 0<period),Nat.add_mul_mod_self_left,
    note,note,q.same]

theorem clock.low (f : Feed) (k : Nat) : clock f (mark k)=false := by
  rw [mark,clock.atTurn _ _ (by decide),note,branch (ideal _ _)]
  rfl

theorem Ready.beat (g : Ready x f i) (a : older (state f 0 i k)=true) :
    Beat (run x) f k := by
  have e : state f 0 i k=on (newer (state f 0 i k)) := by
    rw [on,←a,Twig.pair.restore]
  have q := g.stage k
  rw [e] at q
  intro t l
  rw [snapshot,Int.add_zero]
  exact equal q (ideal _ _) l

theorem beatAll (g : ∀k,Beat r f k) (t : Nat) : r t 0=clock f t := by
  have e := g (t/period) _ (Nat.mod_lt t (by decide))
  rwa [Nat.div_add_mod] at e

theorem Ready.forever (g : Ready x f i) (a : Repeats f 0 p)
    (b : ∀k,older (state f 0 i k)=true) : Cyclic (run x) 0 (period*p) := by
  intro t _
  have e := beatAll (fun k => g.beat (b k))
  rw [e,e,clock.cycle a]

theorem before (g : ∀u,u<k → Beat r f u) (l : t<period*k) : r t 0=clock f t := by
  have e := g (t/period) (by unfold period at *;omega) _ (Nat.mod_lt t (by decide))
  rwa [Nat.div_add_mod] at e

theorem Ready.halts (g : Ready x f i)
    (a : ∀u,u<k → older (state f 0 i u)=true) (b : older (state f 0 i k)=false) :
    Break (run x) f k := by
  constructor
  · intro t l
    by_cases e : t<period*k
    · exact before (fun u q => g.beat (a u q)) e
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show period*k≤t by omega)
    have w : u<24460 := by unfold mark at l;omega
    rw [snapshot,Int.add_zero,clock.atTurn _ _ (by unfold period;omega)]
    exact quiet (g.stage k) (ideal _ _) w
  rw [g.branch,b,clock.low]
  decide

theorem Break.loss (g : Break r f k) (a : Repeats f 0 p) (l : p≤k) :
    FirstLoss r p (mark (k-p)) := by
  have h := a.1
  have e : mark (k-p)+period*p=mark k := by unfold mark period;omega
  constructor
  · intro t u
    rw [g.1 _ (by omega),g.1 _ (by unfold period at *;omega),clock.cycle a]
  rw [e,g.1 (mark (k-p)) (by unfold period at *;omega),←clock.cycle a,e]
  exact g.2

end Rule30.HiddenTile.Ivy.Rim
