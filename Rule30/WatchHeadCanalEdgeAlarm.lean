import Rule30.WatchHeadCanalEdgeTime

/-! Any sufficiently deep Queue address and any prescribed tick.
The board encodes one bit at a single site. Its rightmost
difference arrives exactly at the fixed six-cell detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
open Latch (translate move)

def reference : Fast.Clock where
  x := source
  d := 12
  P := 2
  E := 0
  B := fun j => witness (-205) 12 (2^(1+j))
  H := Fast.Top.returns (k:=0) upperSource (by decide +kernel)
  L := by
    intro j
    have h : Lower source (-205) 0 := safe.1.west.west.west.west.west.phase (by decide)
    have e := h.changed 12 (1+j)
    rw [Nat.pow_add] at e ⊢
    exact e

structure Address where
  j : Nat
  enough : 91≤j

namespace Address
variable (a : Address)

def index : Fin 13 := ⟨(-reference.tap a.j).toNat%13,by omega⟩
def shift := distance a.index
def phase := (-reference.tap a.j).toNat-a.shift

theorem located : reference.tap a.j+↑a.phase= -↑a.shift := by
  have q (j : Nat) : reference.tap j≤12-↑j := by
    induction j with
    | zero =>
      rw [Fast.Clock.tap,show reference.d=12 from rfl]
      omega
    | succ j ih => have := reference.decrease j;omega
  have t := q a.j
  have u := a.enough
  have e : a.shift≤79 := (range a.index).2
  unfold phase
  omega

theorem aligned : (a.phase+a.shift)%13=a.index.val := by
  have p := a.located
  change _=(-reference.tap a.j).toNat%13
  omega

def anchor (t : Nat) := translate a.shift (prepare a.phase t)
def row (t : Nat) (b : Bool) :=
  if b then flip (a.anchor t) (-↑t) else a.anchor t

variable (t : Nat) (b : Bool)

theorem before (u : Nat) : ¬detector.fires (run (a.anchor t) u) := by
  rw [anchor,move,matchesAt]
  intro e
  apply silent a.phase t a.index u
  intro i
  have f := e i
  rw [translate,show 0+↑i.val-↑a.shift= -↑(distance a.index)+↑i.val by
    unfold shift;omega] at f
  exact f

theorem opening (i : Fin 6) :
    run (a.anchor t) t (0+↑i.val)=decide (i.val=0 ∨ 3≤i.val) := by
  rw [anchor,move,complete,translate,
    show 0+↑i.val-↑a.shift= -↑(distance a.index)+↑i.val by unfold shift;omega]
  exact (word a.index a.phase).2 a.aligned i

theorem changed : Rightmost (a.row t true) (a.anchor t) (-↑t) := by
  rw [row,if_pos rfl,flip]
  constructor
  · rw [trial,if_pos rfl]
    cases a.anchor t (-↑t) <;> decide
  intro i hi
  rw [trial,if_neg (by omega)]

theorem tail (u : Nat) (i : Int) (h : -↑t+↑u<i) :
    run (a.row t b) u i=run (a.anchor t) u i := by
  cases b
  · rfl
  exact ((a.changed t).after u).2 _ h

theorem early (u : Nat) (l : u<t) : ¬detector.fires (run (a.row t b) u) := by
  rw [matchesAt]
  intro e
  apply a.before t u
  rw [matchesAt]
  intro i
  exact (a.tail t b u _ (by omega)).symm.trans (e i)

theorem literal : run (a.row t b) t 0=(!b) := by
  have e : run (a.anchor t) t 0=true := a.opening t ⟨0,by decide⟩
  cases b
  · exact e
  have f := ((a.changed t).after t).1
  rw [show (-↑t: Int)+↑t=0 by omega,e] at f
  exact Bool.eq_false_iff.mpr f

theorem pattern (y : Row) (p : ∀ i>0, y i=run (a.anchor t) t i) :
    detector.fires y ↔ y 0=false := by
  rw [matchesAt]
  refine ⟨fun q => q ⟨0,by decide⟩,?_⟩
  intro g i
  by_cases e : i.val=0
  · simp [e,g]
  rw [p _ (by omega),a.opening]
  simp [e]

theorem trigger : detector.fires (run (a.row t b) t) ↔ b=true := by
  rw [a.pattern t _ (fun i hi => a.tail t b t i (by omega)),a.literal]
  simp

theorem edit (v : Bool) :
    detector.fires (trial (run (a.row t b) t) 0 v) ↔ v=false := by
  rw [a.pattern t _ (by
    intro i hi
    rw [trial,if_neg (by omega),a.tail t b t i (by omega)]),trial,if_pos rfl]

theorem decides : detector.eventually (a.row t b) ↔ b=true := by
  refine ⟨?_,fun p => ⟨t,(a.trigger t b).mpr p⟩⟩
  rintro ⟨u,g⟩
  cases b
  · exact False.elim (a.before t u g)
  rfl

end Address
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
