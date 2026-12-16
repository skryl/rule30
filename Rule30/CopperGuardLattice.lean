import Rule30.CouplerDualResult

/-! A labelled graph accepts two kinds of paths. A time path
prescribes a ternary column. Every spatial path starting at that
same vertex promises a compatible binary initial row. Local square
completion is enough, even with nondeterministic successors. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false

structure Graph (α : Type) where
  code : α → Digit
  east : α → α → Prop
  time : α → α → Prop

variable {α : Type} {g : Graph α} {v w : Nat → α}

def Walk (R : α → α → Prop) (v : Nat → α) := ∀k,R (v k) (v (k+1))
def Wall (g : Graph α) (w : Nat → α) := Walk g.time w ∧ ∀t,g.code (w t)=target t

def Lifts (g : Graph α) := ∀u p s,g.east u p → g.time u s →
  ∃q,g.time p q ∧ g.east s q ∧ combine (g.code p) (g.code q)=g.code u

def Square (g : Graph α) (v z : Nat → α) :=
  Walk g.east z ∧ ∀i,g.time (v i) (z i) ∧ combine (g.code (v (i+1)))
    (g.code (z (i+1)))=g.code (v i)

noncomputable def pick (g : Graph α) (u p s : α) : α := by
  classical
  exact if h : ∃q,g.time p q ∧ g.east s q ∧ combine (g.code p) (g.code q)=g.code u
    then Classical.choose h else p

noncomputable def line (g : Graph α) (v : Nat → α) (s : α) : Nat → α
  | 0 => s
  | i+1 => pick g (v i) (v (i+1)) (line g v s i)

variable {u p s : α}

theorem Lifts.pick (h : Lifts g) (e : g.east u p) (d : g.time u s) :
    let q := GuardLattice.pick g u p s
    g.time p q ∧ g.east s q ∧ combine (g.code p) (g.code q)=g.code u := by
  dsimp only [GuardLattice.pick]
  exact dif_pos (h u p s e d) ▸ Classical.choose_spec (h u p s e d)

theorem Lifts.next (h : Lifts g) (e : Walk g.east v) (d : g.time (v 0) s) :
    ∃z,z 0=s ∧ Square g v z := by
  let z := line g v s
  have a (i : Nat) : g.time (v i) (z i) := by
    induction i with
    | zero => exact d
    | succ i ih => exact (h.pick (e i) ih).1
  exact ⟨z,rfl,fun i => (h.pick (e i) (a i)).2.1,
    fun i => ⟨a i,(h.pick (e i) (a i)).2.2⟩⟩

theorem Square.matching (h : Square g v w) (i : Nat) :
    Dual.letter (cell (g.code (v i))) (cell (g.code (v (i+1))))=g.code (v i) := by
  rw [←(h.2 i).2]
  exact Dual.laws.1 _ _

theorem Square.advance (h : Square g v w) (i : Nat) :
    localRule (cell (g.code (v i))) (cell (g.code (v (i+1))))
      (cell (g.code (v (i+2))))=cell (g.code (w (i+1))) := by
  rw [←(h.2 i).2,←(h.2 (i+1)).2]
  exact Dual.laws.2 _ _ _

end Rule30.Copper.GuardLattice
